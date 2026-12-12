// Operating-system adapter only. Rules, seats, records and drawing are generated
// from CJR. SQLite transactions couple durable state with transport receipts.
import std.net.*
import std.sync.*
import std.fs.*
import std.env.*
import std.convert.*
import std.collection.*

foreign func sqlite3_open(name: CString, db: CPointer<CPointer<Unit>>): Int32
foreign func sqlite3_close(db: CPointer<Unit>): Int32
foreign func sqlite3_prepare_v2(db: CPointer<Unit>, sql: CString, size: Int32, statement: CPointer<CPointer<Unit>>, tail: CPointer<CString>): Int32
foreign func sqlite3_bind_text(statement: CPointer<Unit>, index: Int32, value: CString, size: Int32, destructor: CPointer<Unit>): Int32
foreign func sqlite3_step(statement: CPointer<Unit>): Int32
foreign func sqlite3_column_text(statement: CPointer<Unit>, column: Int32): CString
foreign func sqlite3_finalize(statement: CPointer<Unit>): Int32
foreign func sqlite3_errmsg(db: CPointer<Unit>): CString

class Database {
    let handle: CPointer<Unit>
    init(path: String) {
        let out = LibC.malloc<CPointer<Unit>>()
        let name = unsafe { LibC.mallocCString(path) }
        let code = unsafe { sqlite3_open(name,out) }
        this.handle = unsafe { out.read() }
        unsafe { LibC.free(name); LibC.free(out) }
        check(code)
        query("PRAGMA journal_mode=WAL",[])
        query("PRAGMA synchronous=FULL",[])
        query("CREATE TABLE IF NOT EXISTS games(nonce TEXT PRIMARY KEY, record TEXT NOT NULL)",[])
        query("CREATE TABLE IF NOT EXISTS receipts(nonce TEXT, identity TEXT, id TEXT, body TEXT NOT NULL, PRIMARY KEY(nonce,identity,id))",[])
        query("CREATE TABLE IF NOT EXISTS creations(identity TEXT, id TEXT, nonce TEXT NOT NULL, body TEXT NOT NULL, PRIMARY KEY(identity,id))",[])
    }
    func check(code: Int32): Unit {
        if (code != 0) { throw IllegalStateException("SQLite: " + unsafe { sqlite3_errmsg(handle).toString() }) }
    }
    func query(sql: String, arguments: Array<String>): ?String {
        let out = LibC.malloc<CPointer<Unit>>()
        let source = unsafe { LibC.mallocCString(sql) }
        let code = unsafe { sqlite3_prepare_v2(handle,source,-1,out,CPointer<CString>()) }
        let statement = unsafe { out.read() }
        unsafe { LibC.free(source); LibC.free(out) }
        check(code)
        let buffers = ArrayList<CString>()
        try {
            for (i in 0..arguments.size) {
                let value = unsafe { LibC.mallocCString(arguments[i]) }
                buffers.add(value)
                check(unsafe { sqlite3_bind_text(statement,Int32(i+1),value,-1,CPointer<Unit>()) })
            }
            let result = unsafe { sqlite3_step(statement) }
            if (result == 100) { return Some(unsafe { sqlite3_column_text(statement,0).toString() }) }
            if (result != 101) { check(result) }
            return None
        } finally {
            unsafe { sqlite3_finalize(statement) }
            for (buffer in buffers) { unsafe { LibC.free(buffer) } }
        }
    }
    func transaction(action: () -> Unit): Unit {
        query("BEGIN IMMEDIATE",[])
        try { action(); query("COMMIT",[]) }
        catch (e: Exception) { query("ROLLBACK",[]); throw e }
    }
}

let appMutex = Mutex()
class Room {
    var game: Game
    var drawing: ListNode
    let changed = synchronized(appMutex) { appMutex.condition() }
    init(game: Game) {
        this.game = game
        this.drawing = checkedDrawing(game)
        if (!drawing.nonempty) { throw IllegalStateException("Cannot draw stored game") }
    }
}

func decimalList(p: ListNode): String {
    let values = ArrayList<String>()
    var node = p
    while (node.nonempty) { values.add(node.value.toString()); node = node.next }
    String.join(values.toArray(),delimiter:",")
}
func parseIntegers(body: String, limit: Int64): ListNode {
    if (body.isEmpty()) { return empty() }
    let values = body.split(",")
    if (values.size > limit) { throw IllegalArgumentException("Too many integers") }
    var result = empty()
    for (i in 0..values.size) {
        let value=Int64.tryParse(values[values.size-1-i])
        if (value.isNone()) { throw IllegalArgumentException("Invalid integer") }
        result = cons(value.getOrThrow(),result)
    }
    result
}
func validHex(text: String, length: Int64): Bool {
    if (text.size != length) { return false }
    for (x in text.toArray()) {
        if (!((x >= 48 && x <= 57) || (x >= 97 && x <= 102))) { return false }
    }
    true
}
func randomHex(size: Int64): String {
    let data = Array<Byte>(size,repeat:0)
    let device = File("/dev/urandom",OpenMode.Read)
    try {
        var read: Int64 = 0
        while (read < size) {
            let count = device.read(data[read..])
            if (count == 0) { throw IllegalStateException("Random source unavailable") }
            read += count
        }
    } finally { device.close() }
    let digits = "0123456789abcdef".toArray()
    let hex = Array<Byte>(2*size,repeat:0)
    for (i in 0..size) { hex[2*i] = digits[Int64(data[i])/16]; hex[2*i+1] = digits[Int64(data[i])%16] }
    String.fromUtf8(hex)
}
func identityList(text: String): ListNode {
    let digits = "0123456789abcdef".toArray()
    var xs = empty()
    let bytes = text.toArray()
    for (i in 0..32) {
        let j = 31-i
        var high: Int64 = 0; var low: Int64 = 0
        for (k in 0..16) { if (bytes[2*j] == digits[k]) { high=k }; if (bytes[2*j+1] == digits[k]) { low=k } }
        xs = cons(16*high+low,xs)
    }
    xs
}

class HttpRequest {
    let method: String
    let path: String
    let body: String
    let headers: HashMap<String,String>
    init(method: String,path: String,body: String,headers: HashMap<String,String>) {
        this.method=method; this.path=path; this.body=body; this.headers=headers
    }
    func header(key: String): String { headers.get(key) ?? "" }
}
func readRequest(socket: TcpSocket): HttpRequest {
    let bytes = Array<Byte>(16384,repeat:0)
    var used: Int64 = 0; var offset: Int64 = -1
    while (offset < 0) {
        if (used == bytes.size) { throw IllegalArgumentException("Header limit") }
        let count = socket.read(bytes[used..])
        if (count == 0) { throw IllegalArgumentException("Incomplete header") }
        let first = max(0,used-3); used += count
        for (i in first..(used-3)) {
            if (bytes[i] == 13 && bytes[i+1] == 10 && bytes[i+2] == 13 && bytes[i+3] == 10) { offset=i+4; break }
        }
    }
    let lines = String.fromUtf8(bytes[..offset-4]).split("\r\n")
    let request = lines[0].split(" ")
    if (request.size != 3 || request[2] != "HTTP/1.1") { throw IllegalArgumentException("Request line") }
    let headers = HashMap<String,String>()
    for (line in lines[1..]) {
        let pair = line.split(":",2)
        if (pair.size != 2) { throw IllegalArgumentException("Header") }
        let key = pair[0].toAsciiLower()
        if (headers.contains(key) || key == "transfer-encoding") { throw IllegalArgumentException("Ambiguous framing") }
        headers[key]=pair[1].trimAscii()
    }
    let size = Int64.parse(headers.get("content-length") ?? "0")
    if (size < 0 || size > 4096) { throw IllegalArgumentException("Body limit") }
    let body = Array<Byte>(size,repeat:0)
    var copied = min(size,used-offset)
    bytes[offset..offset+copied].copyTo(body)
    while (copied < size) {
        let count = socket.read(body[copied..])
        if (count == 0) { throw IllegalArgumentException("Incomplete body") }
        copied += count
    }
    HttpRequest(request[0],request[1],String.fromUtf8(body),headers)
}

class Application {
    let database: Database
    let rooms = HashMap<String,Room>()
    let origin: String
    let assets: String
    init(database: Database,origin: String,assets: String) { this.database=database;this.origin=origin;this.assets=assets }
    func room(nonce: String): ?Room {
        if (rooms.contains(nonce)) { return rooms.get(nonce) }
        let record=database.query("SELECT record FROM games WHERE nonce=?",[nonce])
        if (record.isNone()) { return None }
        let restored=decodeGame(parseIntegers(record.getOrThrow(),20000))
        if (!restored[0]) { throw IllegalStateException("Invalid stored game") }
        let value=Room(restored[1]);rooms[nonce]=value;return Some(value)
    }
    func snapshot(room: Room,identity: ListNode): String {
        "{\"state\":["+decimalList(publicSnapshot(room.game,identity))+"],\"drawing\":["+decimalList(room.drawing)+"]}"
    }
    func reply(socket: TcpSocket,status: Int64,mime: String,body: String,identity: String): Unit {
        let secure=if (origin.startsWith("https://")) { "; Secure" } else { "" }
        let cookie=if (identity.isEmpty()) { "" } else { "Set-Cookie: sprouts="+identity+"; Path=/; HttpOnly; SameSite=Lax; Max-Age=31536000"+secure+"\r\n" }
        let headers="HTTP/1.1 ${status} Response\r\nConnection: close\r\nCache-Control: no-store\r\n"+
          "Content-Type: ${mime}; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\nReferrer-Policy: no-referrer\r\n"+
          "Content-Security-Policy: default-src 'self'; script-src 'self'; style-src 'self'; img-src 'self' data:; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'self'\r\n"+
          cookie+"Content-Length: ${body.size}\r\n\r\n"
        socket.write(headers.toArray());socket.write(body.toArray())
    }
    func handle(socket: TcpSocket): Unit {
        socket.readTimeout=5*Duration.second;socket.writeTimeout=10*Duration.second
        let r=readRequest(socket)
        if (r.method == "GET" && r.path == "/health") { reply(socket,200,"application/json","{\"ok\":true}","");return }
        if (r.header("host") != origin.split("://",2)[1] ||
          (r.method == "POST" && r.header("origin") != origin)) {
            reply(socket,403,"application/json","{\"error\":\"Origin rejected\"}","");return
        }
        var cookieToken=""
        for (part in r.header("cookie").split(";")) {
            let pair=part.trimAscii().split("=",2)
            if (pair.size == 2 && pair[0] == "sprouts" && validHex(pair[1],64)) { cookieToken=pair[1] }
        }
        if (cookieToken.isEmpty()) { cookieToken=randomHex(32) }
        let token=cookieToken
        let identity=identityList(token)
        let path=r.path.split("?",2)[0]
        if (r.method == "GET" && (path == "/" || (path.startsWith("/g/") && validHex(path[3..],32)))) {
            reply(socket,200,"text/html",String.fromUtf8(File.readFrom(assets+"/index.html")),token);return
        }
        if (r.method == "GET" && ["/app.js","/style.css"].contains(path)) {
            reply(socket,200,if (path == "/app.js") { "text/javascript" } else { "text/css" },String.fromUtf8(File.readFrom(assets+path)),token);return
        }
        let parts=path.split("/")
        if (parts.size == 4 && parts[1] == "api" && parts[2] == "games" && r.method == "POST" && validHex(parts[3],32)) {
            let response=synchronized(appMutex) {
                let previous=database.query("SELECT nonce FROM creations WHERE identity=? AND id=?",[token,parts[3]])
                if (previous.isSome()) {
                    let old=database.query("SELECT body FROM creations WHERE identity=? AND id=?",[token,parts[3]])
                    if (old != Some(r.body)) { (409,"{\"error\":\"Request ID reused\"}") }
                    else { (200,"{\"url\":\"/g/"+previous.getOrThrow()+"\"}") }
                } else {
                    let numeric=Int64.tryParse(r.body)
                    if (numeric.isNone()) { throw IllegalArgumentException("Invalid starting count") }
                    let created=newGameRequest(numeric.getOrThrow(),identity)
                    if (!created[0]) { (400,"{\"error\":\"Choose one to six starting spots\"}") }
                    else {
                        let nonce=randomHex(16)
                        let value=Room(created[1])
                        database.transaction({ =>
                            database.query("INSERT INTO games(nonce,record) VALUES(?,?)",[nonce,decimalList(encodeGame(value.game))])
                            database.query("INSERT INTO creations(identity,id,nonce,body) VALUES(?,?,?,?)",[token,parts[3],nonce,r.body])
                        })
                        rooms[nonce]=value
                        (200,"{\"url\":\"/g/"+nonce+"\"}")
                    }
                }
            }
            reply(socket,response[0],"application/json",response[1],token);return
        }
        if (parts.size < 4 || parts[1] != "api" || parts[2] != "g" || !validHex(parts[3],32)) {
            reply(socket,404,"application/json","{\"error\":\"Not found\"}",token);return
        }
        let response=synchronized(appMutex) {
            let found=room(parts[3])
            if (found.isNone()) { (404,"{\"error\":\"Game not found\"}",false) }
            else {
                let value=found.getOrThrow()
                if (r.method == "GET" && parts.size == 4) { (200,snapshot(value,identity),false) }
                else if (r.method == "GET" && parts.size == 5 && parts[4] == "moves") {
                    var u: Int64 = -1;var v: Int64 = -1
                    let query=r.path.split("?",2)
                    if (query.size == 2) { for (part in query[1].split("&")) {
                        let pair=part.split("=",2)
                        if (pair.size == 2 && pair[0] == "u") { u=Int64.parse(pair[1]) }
                        if (pair.size == 2 && pair[0] == "v") { v=Int64.parse(pair[1]) }
                    }}
                    (200,"{\"revision\":${value.game.revision},\"options\":["+decimalList(enumerateMoves(value.game,u,v))+"]}",false)
                } else if (r.method == "GET" && parts.size == 5 && parts[4] == "stream") {
                    let after=Int64.tryParse(r.header("last-event-id")) ?? -1
                    if (after == value.game.revision) {
                        value.changed.waitUntil({ => value.game.revision != after },timeout:10*Duration.second)
                    }
                    (200,"retry: 1000\nid: ${value.game.revision}\ndata: "+snapshot(value,identity)+"\n\n",true)
                } else if (r.method == "POST" && parts.size == 5 && parts[4] == "preview") {
                    let request=parseIntegers(r.body,16)
                    let result=gameAction(value.game,identity,2,listAt(request,0),listDrop(request,1))
                    if (result[0] != 200) { (result[0],"{\"error\":\"Preview is no longer available\"}",false) }
                    else { (200,snapshot(Room(result[1]),identity),false) }
                } else if (r.method == "POST" && parts.size == 6 && parts[4] == "action" && validHex(parts[5],32)) {
                    let old=database.query("SELECT body FROM receipts WHERE nonce=? AND identity=? AND id=?",[parts[3],token,parts[5]])
                    if (old.isSome()) {
                        if (old != Some(r.body)) { (409,"{\"error\":\"Request ID reused\"}",false) }
                        else { (200,snapshot(value,identity),false) }
                    } else {
                        let request=parseIntegers(r.body,16)
                        let result=gameAction(value.game,identity,listAt(request,0),listAt(request,1),listDrop(request,2))
                        if (result[0] != 200) { (result[0],"{\"error\":\"Action rejected; refresh the game\"}",false) }
                        else {
                            let proposed=Room(result[1])
                            database.transaction({ =>
                                database.query("UPDATE games SET record=? WHERE nonce=?",[decimalList(encodeGame(proposed.game)),parts[3]])
                                database.query("INSERT INTO receipts(nonce,identity,id,body) VALUES(?,?,?,?)",[parts[3],token,parts[5],r.body])
                            })
                            value.game=proposed.game;value.drawing=proposed.drawing;value.changed.notifyAll()
                            (200,snapshot(value,identity),false)
                        }
                    }
                } else { (404,"{\"error\":\"Not found\"}",false) }
            }
        }
        reply(socket,response[0],if (response[2]) { "text/event-stream" } else { "application/json" },response[1],token)
    }
}

func serveSprouts(): Unit {
    let port=UInt16.parse(getVariable("PORT") ?? "8080")
    let domain=getVariable("RAILWAY_PUBLIC_DOMAIN")
    let origin=getVariable("PUBLIC_ORIGIN") ?? (if (domain.isSome()) { "https://"+domain.getOrThrow() } else { "http://127.0.0.1:${port}" })
    let home=getVariable("SPROUTS_DATA") ?? "build/data"
    if (!exists(home)) { Directory.create(home,recursive:true) }
    let app=Application(Database(home+"/sprouts.sqlite"),origin,getVariable("SPROUTS_ASSETS") ?? "web")
    let listener=TcpServerSocket(bindAt:IPSocketAddress("0.0.0.0",port));listener.bind()
    println("Sprouts listening at "+origin)
    while (true) {
        let socket=listener.accept()
        spawn { =>
            try { app.handle(socket) }
            catch (_: IllegalArgumentException) { try { app.reply(socket,400,"application/json","{\"error\":\"Invalid request\"}","") } catch (_: Exception) {} }
            catch (_: Exception) { try { app.reply(socket,500,"application/json","{\"error\":\"Request could not be completed\"}","") } catch (_: Exception) {} }
            finally { socket.close() }
        }
    }
}
