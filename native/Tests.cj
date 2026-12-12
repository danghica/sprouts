import std.collection.*

func require(ok: Bool, message: String): Unit {
    if (!ok) { throw IllegalStateException(message) }
}
func testIdentity(value: Int64): ListNode {
    var xs = empty()
    for (_ in 0..32) { xs = cons(value, xs) }
    xs
}
func testInvariants(g: Game): Unit {
    let record=encodeGame(g)
    let restored=decodeGame(record)
    require(restored[0], "record decoder accepts encoder output")
    require(listEqual(record,encodeGame(restored[1])), "record round trip")
    let moves = length(g.history) / 2
    require(g.count == g.initial + moves, "spot count")
    let degrees = Array<Int64>(g.count, repeat: 0)
    let components = Array<Int64>(g.count, {i => i})
    for (i in 0..moves) {
        let u = listAt(g.history, 2*i); let v = listAt(g.history, 2*i+1)
        let w = g.initial+i
        require(u >= 0 && u < w && v >= 0 && v < w, "history endpoints")
        degrees[u]++; degrees[v]++; degrees[w] += 2
        var root = components[u]
        let other = components[v]
        for (j in 0..g.count) {
            if (components[j] == other || components[j] == components[w]) { components[j] = root }
        }
    }
    var lives: Int64 = 0
    for (i in 0..g.count) {
        require(degrees[i] == listAt(g.degrees, i), "degree agrees with independent history count")
        require(degrees[i] >= 0 && degrees[i] <= 3, "degree bound")
        lives += 3-degrees[i]
    }
    require(lives == 3*g.initial-moves, "life accounting")
    let seen = Array<Int64>(4*moves, repeat: 0)
    var outer: Int64 = 0
    var f = g.regions
    while (f.present) {
        if (f.outside) { outer++ }
        var bs = f.boundaries
        require(bs.present, "nonempty region")
        while (bs.present) {
            let size = length(bs.darts)
            require(size > 0, "nonempty boundary")
            for (i in 0..size) {
                let d = listAt(bs.darts,i)
                if (d < 0) {
                    require(size == 1 && listAt(g.degrees, dartSource(g,d)) == 0, "isolated spot")
                } else {
                    require(d < 4*moves, "dart bounds")
                    seen[d]++
                    let opposite = if (d % 2 == 0) { d+1 } else { d-1 }
                    require(dartSource(g,opposite) == dartSource(g,listAt(bs.darts,(i+1)%size)), "boundary continuity")
                }
            }
            bs = bs.next
        }
        f = f.next
    }
    require(outer == 1, "unique exterior")
    for (count in seen) { require(count == 1, "every dart occurs once") }
    var c: Int64 = 0
    for (i in 0..g.count) {
        var first = true
        for (j in 0..i) { if (components[j] == components[i]) { first = false } }
        if (first) { c++ }
    }
    require(g.count - 2*moves + regionLength(g.regions) == c + 1, "Euler characteristic")
}

func orientTest(ax: Int64, ay: Int64, bx: Int64, by: Int64, px: Int64, py: Int64): Int64 {
    (bx-ax)*(py-ay)-(by-ay)*(px-ax)
}
func segmentTest(a: Array<Int64>, b: Array<Int64>): Bool {
    let x = orientTest(a[0],a[1],a[2],a[3],b[0],b[1])
    let y = orientTest(a[0],a[1],a[2],a[3],b[2],b[3])
    let z = orientTest(b[0],b[1],b[2],b[3],a[0],a[1])
    let w = orientTest(b[0],b[1],b[2],b[3],a[2],a[3])
    (x*y < 0 && z*w < 0) ||
      pointOnSegment(a[0],a[1],a[2],a[3],b[0],b[1]) ||
      pointOnSegment(a[0],a[1],a[2],a[3],b[2],b[3]) ||
      pointOnSegment(b[0],b[1],b[2],b[3],a[0],a[1]) ||
      pointOnSegment(b[0],b[1],b[2],b[3],a[2],a[3])
}
func testDrawing(g: Game): Unit {
    let drawing = checkedDrawing(g)
    require(drawing.nonempty, "layout must succeed")
    let count = listAt(drawing,0); let edges = listAt(drawing,1)
    require(count == g.count && edges == length(g.history), "drawing shape")
    let lines = Array<Array<Int64>>(2*edges, { _ => Array<Int64>(6,repeat:0) })
    for (i in 0..edges) {
        let offset = 2+2*count+4*i
        let u = listAt(drawing,offset); let v = listAt(drawing,offset+1)
        let mx = listAt(drawing,offset+2); let my = listAt(drawing,offset+3)
        require(u == dartSource(g,2*i) && v == dartSource(g,2*i+1), "drawing edge identity")
        lines[2*i] = [listAt(drawing,2+2*u),listAt(drawing,3+2*u),mx,my,u,count+i]
        lines[2*i+1] = [mx,my,listAt(drawing,2+2*v),listAt(drawing,3+2*v),count+i,v]
    }
    for (i in 0..2*edges) {
        let a = lines[i]
        require(a[0] != a[2] || a[1] != a[3], "nondegenerate segment")
        for (v in 0..count) {
            if (v != a[4] && v != a[5]) {
                require(!pointOnSegment(a[0],a[1],a[2],a[3],listAt(drawing,2+2*v),listAt(drawing,3+2*v)), "segment avoids unrelated spots")
            }
        }
        for (j in 0..i) {
            let b = lines[j]
            let shared = a[4] == b[4] || a[4] == b[5] || a[5] == b[4] || a[5] == b[5]
            if (!shared) { require(!segmentTest(a,b), "no intersections or touches") }
        }
    }
}

let outcomes = HashMap<String,Bool>()
var searched: Int64 = 0
func solveSmall(g: Game): Bool {
    if (!hasMove(g)) { return false }
    let parts = ArrayList<String>()
    var p = encodeGame(g)
    while (p.nonempty) { parts.add(p.value.toString()); p=p.next }
    let key = String.join(parts.toArray(),delimiter:",")
    if (outcomes.contains(key)) { return outcomes.get(key).getOrThrow() }
    searched++
    require(searched < 100000, "small-game search bound")
    let choices=enumerateMoves(g,-1,-1)
    for (i in 0..(length(choices)/7)) {
        let choice=listTake(listDrop(choices,7*i),7)
        if (!solveSmall(applySelection(g,choice))) { outcomes[key]=true;return true }
    }
    outcomes[key]=false;return false
}

func runNativeTests(): Unit {
    require(pointOnSegment(0,0,8,8,3,3), "interior point")
    require(pointOnSegment(8,8,0,0,3,3), "reversed segment")
    require(!pointOnSegment(0,0,8,8,9,9), "point beyond endpoint")
    require(!capacity(0,0,2,2), "loop consumes two lives")
    let a = testIdentity(1); let b = testIdentity(2); let spectator = testIdentity(3)
    require(!newGameRequest(0,a)[0] && !newGameRequest(7,a)[0], "starting count bounds")
    require(!decodeGame(empty())[0], "truncated record rejected")
    let fresh = createGame(3,a)
    let drawn = applySelection(fresh,listTake(enumerateMoves(fresh,-1,-1),7))
    let grid = checkedDrawing(drawn)
    require(grid.nonempty, "range regression layout")
    require(!validateDrawing(drawn,listSet(grid,2,257)), "out-of-range coordinate rejected")
    require(!validateDrawing(drawn,listSet(grid,2,9223372036854775807)), "maximum native integer rejected before arithmetic")
    require(!validateDrawing(drawn,listSet(grid,2,-1)), "negative coordinate rejected")
    for (spots in 1..3) {
        let g=gameAction(createGame(spots,a),b,1,0,empty())[1]
        require(!solveSmall(g), "known one- and two-spot losses")
    }
    var games: Int64 = 0; var checked: Int64 = 0
    for (spots in 1..7) {
        for (seed in 0..40) {
            var g = createGame(spots,a)
            require(role(g,a) == 0 && role(g,b) == -1, "initial seats")
            let joined = gameAction(g,b,1,0,empty())
            require(joined[0] == 200, "join")
            g = joined[1]
            require(role(g,b) == 1 && role(g,spectator) == -1, "joined seats")
            require(gameAction(g,spectator,1,0,empty())[0] == 409, "full game")
            var random = seed+1
            while (g.phase == 1) {
                testInvariants(g)
                testDrawing(g)
                let choices = enumerateMoves(g,-1,-1)
                let count = length(choices)/7
                require((count > 0) == hasMove(g), "enumerator and terminal detector agree")
                require(count > 0, "active game has a move")
                random = (random*48271)%2147483647
                let m = listTake(listDrop(choices,(random%count)*7),7)
                require(validSelection(g,m), "generated selection is valid")
                let identity = if (g.turn == 0) { a } else { b }
                require(gameAction(g,spectator,2,g.revision,m)[0] == 403, "spectator cannot move")
                let result = gameAction(g,identity,2,g.revision,m)
                require(result[0] == 200, "selected move accepted")
                require(gameAction(result[1],identity,2,g.revision,m)[0] == 409, "stale action rejected")
                g = result[1]
                require(g.count-g.initial < 3*spots, "finite play bound")
                checked++
            }
            testInvariants(g)
            testDrawing(g)
            require(!hasMove(g) && !enumerateMoves(g,-1,-1).nonempty, "terminal has no moves")
            require(g.winner == 1-g.turn, "last mover wins")
            games++
        }
    }
    println("Passed ${games} complete games and ${checked} moves; topology, geometry and record invariants passed. Small-game solver checked ${searched} positions.")
}

func nativeTests(): Unit { try { runNativeTests() } catch (e: Exception) { println("TEST FAILURE: " + e.toString()); throw e } }
