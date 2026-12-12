import Sprouts.Cjr.Builder

/-! The topological game engine. A boundary contains directed edge IDs (darts).
An isolated spot is represented by the single negative marker -(spot+1).
Each move allocates four darts, so opposite darts remain distinguishable even
when the two resulting edges have the same pair of endpoints. -/
namespace Sprouts.Cjr.Engine
open _root_.Cjr
open Build

def declarations : List Cangjie.Decl := [
  ⟨"Boundary", [("present","Bool"),("darts","ListNode"),("next","Boundary"),("reserved","Int64")]⟩,
  ⟨"Region", [("present","Bool"),("outside","Bool"),("boundaries","Boundary"),("next","Region"),("reserved","Int64")]⟩,
  ⟨"Game", [("degrees","ListNode"),("regions","Region"),("turn","Int64"),("phase","Int64"),
    ("revision","Int64"),("winner","Int64"),("initial","Int64"),("history","ListNode"),
    ("seat1","ListNode"),("seat2","ListNode"),("count","Int64")]⟩]

def listFns : List Cangjie.Fn := [
  Build.fn "listAt" [("p","ListNode"),("i","Int64")] "Int64"
    (Build.cond (Build.and (Build.get (Build.v "p") 0) (Build.le (Build.n 0) (Build.v "i")))
      (Build.cond (Build.eq (Build.v "i") (Build.n 0)) (Build.get (Build.v "p") 1)
        (Build.call "listAt" [Build.get (Build.v "p") 2, Build.sub (Build.v "i") (Build.n 1)])) (Build.n (-1))),
  Build.fn "listDrop" [("p","ListNode"),("i","Int64")] "ListNode"
    (Build.cond (Build.and (Build.get (Build.v "p") 0) (Build.lt (Build.n 0) (Build.v "i")))
      (Build.call "listDrop" [Build.get (Build.v "p") 2, Build.sub (Build.v "i") (Build.n 1)]) (Build.v "p")),
  Build.fn "listTake" [("p","ListNode"),("i","Int64")] "ListNode"
    (Build.cond (Build.and (Build.get (Build.v "p") 0) (Build.lt (Build.n 0) (Build.v "i")))
      (Build.cons (Build.get (Build.v "p") 1) (Build.call "listTake" [Build.get (Build.v "p") 2, Build.sub (Build.v "i") (Build.n 1)])) Build.nil),
  Build.fn "listSet" [("p","ListNode"),("i","Int64"),("x","Int64")] "ListNode"
    (Build.cond (Build.get (Build.v "p") 0)
      (Build.cond (Build.eq (Build.v "i") (Build.n 0)) (Build.cons (Build.v "x") (Build.get (Build.v "p") 2))
        (Build.cons (Build.get (Build.v "p") 1) (Build.call "listSet" [Build.get (Build.v "p") 2, Build.sub (Build.v "i") (Build.n 1),Build.v "x"]))) (Build.v "p")),
  Build.fn "listEqual" [("p","ListNode"),("q","ListNode")] "Bool"
    (Build.cond (Build.get (Build.v "p") 0)
      (Build.cond (Build.get (Build.v "q") 0)
        (Build.and (Build.eq (Build.get (Build.v "p") 1) (Build.get (Build.v "q") 1)) (Build.call "listEqual" [Build.get (Build.v "p") 2,Build.get (Build.v "q") 2])) (Build.b false))
      (Build.neg (Build.get (Build.v "q") 0))),
  Build.fn "listRotate" [("p","ListNode"),("i","Int64")] "ListNode"
    (Build.append (Build.call "listDrop" [Build.v "p",Build.v "i"]) (Build.call "listTake" [Build.v "p",Build.v "i"])),
  Build.fn "pow2" [("i","Int64")] "Int64"
    (Build.cond (Build.le (Build.v "i") (Build.n 0)) (Build.n 1) (Build.mul (Build.n 2) (Build.call "pow2" [Build.sub (Build.v "i") (Build.n 1)]))) ]

def emptyBoundary : Expr := Build.node [Build.b false,Build.nil,.val (.lit .unit),Build.n 0]
def boundary (darts next : Expr) := Build.node [Build.b true,darts,next,Build.n 0]
def emptyRegion : Expr := Build.node [Build.b false,Build.b false,Build.call "emptyBoundary" [],.val (.lit .unit),Build.n 0]
def region (outside boundaries next : Expr) := Build.node [Build.b true,outside,boundaries,next,Build.n 0]
def regions (g : Expr) := Build.get g 1
def degrees (g : Expr) := Build.get g 0
def history (g : Expr) := Build.get g 7

def structureFns : List Cangjie.Fn := [
  Build.fn "emptyBoundary" [] "Boundary" emptyBoundary,
  Build.fn "emptyRegion" [] "Region" emptyRegion,
  Build.fn "boundaryAt" [("p","Boundary"),("i","Int64")] "Boundary"
    (Build.cond (Build.and (Build.get (Build.v "p") 0) (Build.lt (Build.n 0) (Build.v "i")))
      (Build.call "boundaryAt" [Build.get (Build.v "p") 2, Build.sub (Build.v "i") (Build.n 1)]) (Build.v "p")),
  Build.fn "regionAt" [("p","Region"),("i","Int64")] "Region"
    (Build.cond (Build.and (Build.get (Build.v "p") 0) (Build.lt (Build.n 0) (Build.v "i")))
      (Build.call "regionAt" [Build.get (Build.v "p") 3, Build.sub (Build.v "i") (Build.n 1)]) (Build.v "p")),
  Build.fn "boundaryLength" [("p","Boundary")] "Int64"
    (Build.cond (Build.get (Build.v "p") 0) (Build.add (Build.n 1) (Build.call "boundaryLength" [Build.get (Build.v "p") 2])) (Build.n 0)),
  Build.fn "regionLength" [("p","Region")] "Int64"
    (Build.cond (Build.get (Build.v "p") 0) (Build.add (Build.n 1) (Build.call "regionLength" [Build.get (Build.v "p") 3])) (Build.n 0)),
  Build.fn "dartSource" [("g","Game"),("d","Int64")] "Int64"
    (Build.cond (Build.lt (Build.v "d") (Build.n 0)) (Build.sub (Build.n (-1)) (Build.v "d"))
      (Build.bind "part" (Build.rem (Build.v "d") (Build.n 4))
        (Build.cond (Build.eq (Build.v "part") (Build.n 0)) (Build.item (history (Build.v "g")) (Build.mul (Build.div (Build.v "d") (Build.n 4)) (Build.n 2)))
          (Build.cond (Build.eq (Build.v "part") (Build.n 3))
            (Build.item (history (Build.v "g")) (Build.add (Build.mul (Build.div (Build.v "d") (Build.n 4)) (Build.n 2)) (Build.n 1)))
            (Build.add (Build.get (Build.v "g") 6) (Build.div (Build.v "d") (Build.n 4))))))),
  Build.fn "stripIsolated" [("p","ListNode")] "ListNode"
    (Build.cond (Build.lt (Build.item (Build.v "p") (Build.n 0)) (Build.n 0)) Build.nil (Build.v "p")),
  Build.fn "role" [("g","Game"),("identity","ListNode")] "Int64"
    (Build.cond (Build.eq (Build.len (Build.v "identity")) (Build.n 32))
      (Build.cond (Build.call "listEqual" [Build.get (Build.v "g") 8,Build.v "identity"]) (Build.n 0)
        (Build.cond (Build.call "listEqual" [Build.get (Build.v "g") 9,Build.v "identity"]) (Build.n 1) (Build.n (-1)))) (Build.n (-1))),
  Build.fn "copyGame" [("g","Game")] "Game"
    (Build.node ((List.range 11).map (Build.get (Build.v "g")))),
  Build.fn "createGame" [("spots","Int64"),("identity","ListNode")] "Game"
    (Build.scope "ds" Build.nil (Build.scope "bs" (Build.call "emptyBoundary" [])
    (Build.scope "i" (Build.sub (Build.v "spots") (Build.n 1)) (Build.seqs [
      Build.loop (Build.le (Build.n 0) (Build.v "i")) (Build.seqs [
        Build.assign "ds" (Build.cons (Build.n 0) (Build.v "ds")),
        Build.assign "bs" (boundary (Build.singleton (Build.sub (Build.n (-1)) (Build.v "i"))) (Build.v "bs")),
        Build.assign "i" (Build.sub (Build.v "i") (Build.n 1))]),
      Build.node [Build.v "ds",region (Build.b true) (Build.v "bs") (Build.call "emptyRegion" []),Build.n 0,Build.n 0,Build.n 0,Build.n (-1),Build.v "spots",Build.nil,Build.v "identity",Build.nil,Build.v "spots"]])))) ]

/-- Selection = [face,boundary1,corner1,boundary2,corner2,partition,outerSide]. -/
def validSelectionBody : Expr := Id.run do
  let indices := Build.all [Build.eq (Build.len (Build.v "m")) (Build.n 7),Build.le (Build.n 0) (Build.v "fi"),Build.lt (Build.v "fi") (Build.call "regionLength" [regions (Build.v "g")]),
    Build.le (Build.n 0) (Build.v "bi"),Build.le (Build.n 0) (Build.v "bj"),Build.le (Build.n 0) (Build.v "pi"),Build.le (Build.n 0) (Build.v "pj")]
  let choices := Build.all [Build.call "capacity" [Build.v "u",Build.v "w",Build.item (degrees (Build.v "g")) (Build.v "u"),Build.item (degrees (Build.v "g")) (Build.v "w")],
    Build.cond (Build.eq (Build.v "bi") (Build.v "bj"))
      (Build.all [Build.le (Build.n 0) (Build.v "mask"),Build.lt (Build.v "mask") (Build.call "pow2" [Build.sub (Build.call "boundaryLength" [Build.get (Build.v "f") 2]) (Build.n 1)]),
        Build.le (Build.n 0) (Build.v "side"),Build.le (Build.v "side") (Build.cond (Build.get (Build.v "f") 1) (Build.n 1) (Build.n 0))])
      (Build.and (Build.eq (Build.v "mask") (Build.n 0)) (Build.eq (Build.v "side") (Build.n 0)))]
  let endpoints := Build.binds [("u",Build.call "dartSource" [Build.v "g",Build.item (Build.v "a") (Build.v "pi")]),
    ("w",Build.call "dartSource" [Build.v "g",Build.item (Build.v "z") (Build.v "pj")])] choices
  let corners := Build.binds [("a",Build.get (Build.call "boundaryAt" [Build.get (Build.v "f") 2,Build.v "bi"]) 1),
    ("z",Build.get (Build.call "boundaryAt" [Build.get (Build.v "f") 2,Build.v "bj"]) 1)]
    (Build.cond (Build.and (Build.lt (Build.v "pi") (Build.len (Build.v "a"))) (Build.lt (Build.v "pj") (Build.len (Build.v "z")))) endpoints (Build.b false))
  let face := Build.bind "f" (Build.call "regionAt" [regions (Build.v "g"),Build.v "fi"])
    (Build.cond (Build.and (Build.lt (Build.v "bi") (Build.call "boundaryLength" [Build.get (Build.v "f") 2]))
      (Build.lt (Build.v "bj") (Build.call "boundaryLength" [Build.get (Build.v "f") 2]))) corners (Build.b false))
  return Build.binds ((["fi","bi","pi","bj","pj","mask","side"].zipIdx).map
    (fun (name,i) => (name,Build.item (Build.v "m") (Build.n i)))) (Build.cond indices face (Build.b false))

def selectionFns : List Cangjie.Fn := [
  Build.fn "validSelection" [("g","Game"),("m","ListNode")] "Bool" validSelectionBody,
  Build.fn "makeSelection" [("fi","Int64"),("bi","Int64"),("pi","Int64"),("bj","Int64"),("pj","Int64"),("mask","Int64"),("side","Int64")] "ListNode"
    ((["fi","bi","pi","bj","pj","mask","side"].map Build.v).foldr Build.cons Build.nil) ]

def predicateFn (name : String) (arity : Nat) (test : Test) : Cangjie.Fn :=
  let names := (List.range arity).map (fun i => "p" ++ toString i)
  Build.fn name (names.map (fun x => (x,"Int64"))) "Bool"
    (test.code (.struct [] (names.map Build.v)))

def predicateFns : List Cangjie.Fn := [
  predicateFn "capacity" 4 capacity,
  predicateFn "mayPlay" 5 mayPlay,
  predicateFn "pointOnSegment" 6 pointOnSegment,
  predicateFn "segmentsSeparated" 8 segmentsSeparated,
  predicateFn "raysSafe" 6 raysSafe ]

def hasMoveBody : Expr := Id.run do
  let dart := Build.binds [("u",Build.call "dartSource" [Build.v "g",Build.get (Build.v "ds") 1]),
    ("degree",Build.item (degrees (Build.v "g")) (Build.v "u"))] (Build.seqs [
      Build.cond (Build.le (Build.v "degree") (Build.n 1)) (Build.assign "found" (Build.b true)) Build.unit,
      Build.cond (Build.eq (Build.v "degree") (Build.n 2))
        (Build.cond (Build.eq (Build.v "first") (Build.n (-1))) (Build.assign "first" (Build.v "u"))
          (Build.cond (Build.neg (Build.eq (Build.v "first") (Build.v "u"))) (Build.assign "found" (Build.b true)) Build.unit)) Build.unit,
      Build.assign "ds" (Build.get (Build.v "ds") 2)])
  let boundaryLoop := Build.scope "ds" (Build.get (Build.v "bs") 1) (Build.seqs [
    Build.loop (Build.and (Build.get (Build.v "ds") 0) (Build.neg (Build.v "found"))) dart,
    Build.assign "bs" (Build.get (Build.v "bs") 2)])
  let faceLoop := Build.scopes [("bs",Build.get (Build.v "fs") 2),("first",Build.n (-1))] (Build.seqs [
    Build.loop (Build.and (Build.get (Build.v "bs") 0) (Build.neg (Build.v "found"))) boundaryLoop,
    Build.assign "fs" (Build.get (Build.v "fs") 3)])
  return Build.scopes [("fs",regions (Build.v "g")),("found",Build.b false)] (Build.seqs [
    Build.loop (Build.and (Build.get (Build.v "fs") 0) (Build.neg (Build.v "found"))) faceLoop,Build.v "found"])

def enumerateBody : Expr := Id.run do
  let advance (name : String) := Build.assign name (Build.add (Build.v name) (Build.n 1))
  let emit := Build.bind "m" (Build.call "makeSelection" [Build.v "fi",Build.v "bi",Build.v "pi",Build.v "bj",Build.v "pj",Build.v "mask",Build.v "side"])
    (Build.seqs [Build.cond (Build.call "validSelection" [Build.v "g",Build.v "m"])
      (Build.assign "result" (Build.append (Build.call "reverse" [Build.v "m"]) (Build.v "result"))) Build.unit,advance "side"])
  let sides := Build.scope "side" (Build.n 0) (Build.seqs [
    Build.loop (Build.le (Build.v "side") (Build.cond (Build.and (Build.eq (Build.v "bi") (Build.v "bj")) (Build.get (Build.v "f") 1)) (Build.n 1) (Build.n 0))) emit,
    advance "mask"])
  let masks := Build.scope "mask" (Build.n 0)
    (Build.loop (Build.lt (Build.v "mask") (Build.cond (Build.eq (Build.v "bi") (Build.v "bj")) (Build.call "pow2" [Build.sub (Build.v "bc") (Build.n 1)]) (Build.n 1))) sides)
  let secondCorner := Build.bind "w" (Build.call "dartSource" [Build.v "g",Build.item (Build.v "z") (Build.v "pj")]) (Build.seqs [
    Build.cond (Build.or (Build.lt (Build.v "filterU") (Build.n 0)) (Build.or
      (Build.and (Build.eq (Build.v "u") (Build.v "filterU")) (Build.eq (Build.v "w") (Build.v "filterV")))
      (Build.and (Build.eq (Build.v "w") (Build.v "filterU")) (Build.eq (Build.v "u") (Build.v "filterV"))))) masks Build.unit,
    advance "pj"])
  let secondBoundary := Build.bind "z" (Build.get (Build.call "boundaryAt" [Build.get (Build.v "f") 2,Build.v "bj"]) 1)
    (Build.scope "pj" (Build.cond (Build.eq (Build.v "bi") (Build.v "bj")) (Build.v "pi") (Build.n 0)) (Build.seqs [
      Build.loop (Build.lt (Build.v "pj") (Build.len (Build.v "z"))) secondCorner,advance "bj"]))
  let firstCorner := Build.bind "u" (Build.call "dartSource" [Build.v "g",Build.item (Build.v "a") (Build.v "pi")])
    (Build.scope "bj" (Build.v "bi") (Build.seqs [Build.loop (Build.lt (Build.v "bj") (Build.v "bc")) secondBoundary,advance "pi"]))
  let firstBoundary := Build.bind "a" (Build.get (Build.call "boundaryAt" [Build.get (Build.v "f") 2,Build.v "bi"]) 1)
    (Build.scope "pi" (Build.n 0) (Build.seqs [Build.loop (Build.lt (Build.v "pi") (Build.len (Build.v "a"))) firstCorner,advance "bi"]))
  let face := Build.binds [("f",Build.call "regionAt" [regions (Build.v "g"),Build.v "fi"]),
    ("bc",Build.call "boundaryLength" [Build.get (Build.v "f") 2])]
    (Build.scope "bi" (Build.n 0) (Build.seqs [Build.loop (Build.lt (Build.v "bi") (Build.v "bc")) firstBoundary,advance "fi"]))
  return Build.scopes [("result",Build.nil),("fi",Build.n 0)] (Build.seqs [
    Build.loop (Build.lt (Build.v "fi") (Build.call "regionLength" [regions (Build.v "g")])) face,Build.call "reverse" [Build.v "result"]])

def boundaryFns : List Cangjie.Fn := [
  Build.fn "hasMove" [("g","Game")] "Bool" hasMoveBody,
  Build.fn "enumerateMoves" [("g","Game"),("filterU","Int64"),("filterV","Int64")] "ListNode" enumerateBody,
  Build.fn "remainingBoundaries" [("bs","Boundary"),("i","Int64"),("skip1","Int64"),("skip2","Int64")] "Boundary"
    (Build.cond (Build.get (Build.v "bs") 0)
      (Build.bind "tail" (Build.call "remainingBoundaries" [Build.get (Build.v "bs") 2,Build.add (Build.v "i") (Build.n 1),Build.v "skip1",Build.v "skip2"])
        (Build.cond (Build.or (Build.eq (Build.v "i") (Build.v "skip1")) (Build.eq (Build.v "i") (Build.v "skip2"))) (Build.v "tail")
          (boundary (Build.get (Build.v "bs") 1) (Build.v "tail")))) (Build.call "emptyBoundary" [])),
  Build.fn "partitionBoundaries" [("bs","Boundary"),("i","Int64"),("skip","Int64"),("bit","Int64"),("mask","Int64"),("side","Int64")] "Boundary"
    (Build.cond (Build.get (Build.v "bs") 0)
      (Build.cond (Build.eq (Build.v "i") (Build.v "skip"))
        (Build.call "partitionBoundaries" [Build.get (Build.v "bs") 2,Build.add (Build.v "i") (Build.n 1),Build.v "skip",Build.v "bit",Build.v "mask",Build.v "side"])
        (Build.bind "tail" (Build.call "partitionBoundaries" [Build.get (Build.v "bs") 2,Build.add (Build.v "i") (Build.n 1),Build.v "skip",Build.add (Build.v "bit") (Build.n 1),Build.v "mask",Build.v "side"])
          (Build.cond (Build.eq (Build.rem (Build.div (Build.v "mask") (Build.call "pow2" [Build.v "bit"])) (Build.n 2)) (Build.v "side"))
            (boundary (Build.get (Build.v "bs") 1) (Build.v "tail")) (Build.v "tail")))) (Build.call "emptyBoundary" [])),
  Build.fn "replaceRegion" [("rs","Region"),("i","Int64"),("replacement","Region")] "Region"
    (Build.cond (Build.eq (Build.v "i") (Build.n 0)) (Build.v "replacement")
      (region (Build.get (Build.v "rs") 1) (Build.get (Build.v "rs") 2)
        (Build.call "replaceRegion" [Build.get (Build.v "rs") 3,Build.sub (Build.v "i") (Build.n 1),Build.v "replacement"]))) ]

def applyBody : Expr := Id.run do
  let partition (side : Int) := Build.call "partitionBoundaries" [Build.get (Build.v "f") 2,Build.n 0,Build.v "bi",Build.n 0,Build.item (Build.v "m") (Build.n 5),Build.n side]
  let split := Build.binds [
    ("distance",Build.rem (Build.add (Build.sub (Build.item (Build.v "m") (Build.n 4)) (Build.item (Build.v "m") (Build.n 2))) (Build.len (Build.v "a"))) (Build.len (Build.v "a"))),
    ("left",Build.append (Build.call "listTake" [Build.v "normalA",Build.v "distance"]) (Build.v "backward")),
    ("right",Build.append (Build.call "listDrop" [Build.v "normalA",Build.v "distance"]) (Build.v "forward"))]
    (Build.assign "replacement" (region (Build.and (Build.get (Build.v "f") 1) (Build.eq (Build.item (Build.v "m") (Build.n 6)) (Build.n 0)))
      (boundary (Build.v "left") (partition 0))
      (region (Build.and (Build.get (Build.v "f") 1) (Build.eq (Build.item (Build.v "m") (Build.n 6)) (Build.n 1)))
        (boundary (Build.v "right") (partition 1)) (Build.get (Build.v "f") 3))))
  let merge := Build.assign "replacement" (region (Build.get (Build.v "f") 1)
    (boundary (Build.append (Build.v "forward") (Build.append (Build.v "normalZ") (Build.append (Build.v "backward") (Build.v "normalA"))))
      (Build.call "remainingBoundaries" [Build.get (Build.v "f") 2,Build.n 0,Build.v "bi",Build.v "bj"])) (Build.get (Build.v "f") 3))
  let updates := Build.seqs [
    Build.cond (Build.eq (Build.v "bi") (Build.v "bj")) split merge,
    Build.set (Build.v "next") 1 (Build.call "replaceRegion" [regions (Build.v "g"),Build.item (Build.v "m") (Build.n 0),Build.v "replacement"]),
    Build.set (Build.v "next") 0 (Build.append
      (Build.call "listSet" [Build.call "listSet" [degrees (Build.v "g"),Build.v "u",Build.add (Build.item (degrees (Build.v "g")) (Build.v "u")) (Build.n 1)],
        Build.v "w",Build.add (Build.item (degrees (Build.v "g")) (Build.v "w")) (Build.cond (Build.eq (Build.v "u") (Build.v "w")) (Build.n 2) (Build.n 1))]) (Build.singleton (Build.n 2))),
    Build.set (Build.v "next") 7 (Build.append (history (Build.v "g")) (Build.cons (Build.v "u") (Build.singleton (Build.v "w")))),
    Build.set (Build.v "next") 10 (Build.add (Build.get (Build.v "g") 10) (Build.n 1)),
    Build.set (Build.v "next") 2 (Build.sub (Build.n 1) (Build.get (Build.v "g") 2)),
    Build.set (Build.v "next") 4 (Build.add (Build.get (Build.v "g") 4) (Build.n 1)),
    Build.cond (Build.neg (Build.call "hasMove" [Build.v "next"]))
      (Build.seqs [Build.set (Build.v "next") 3 (Build.n 2),Build.set (Build.v "next") 5 (Build.get (Build.v "g") 2)]) Build.unit,
    Build.v "next"]
  return Build.binds [
    ("f",Build.call "regionAt" [regions (Build.v "g"),Build.item (Build.v "m") (Build.n 0)]),
    ("bi",Build.item (Build.v "m") (Build.n 1)),("bj",Build.item (Build.v "m") (Build.n 3)),
    ("a",Build.call "listRotate" [Build.get (Build.call "boundaryAt" [Build.get (Build.v "f") 2,Build.v "bi"]) 1,Build.item (Build.v "m") (Build.n 2)]),
    ("z",Build.call "listRotate" [Build.get (Build.call "boundaryAt" [Build.get (Build.v "f") 2,Build.v "bj"]) 1,Build.item (Build.v "m") (Build.n 4)]),
    ("u",Build.call "dartSource" [Build.v "g",Build.item (Build.v "a") (Build.n 0)]),
    ("w",Build.call "dartSource" [Build.v "g",Build.item (Build.v "z") (Build.n 0)]),
    ("base",Build.mul (Build.sub (Build.get (Build.v "g") 10) (Build.get (Build.v "g") 6)) (Build.n 4)),
    ("forward",Build.cons (Build.v "base") (Build.singleton (Build.add (Build.v "base") (Build.n 2)))),
    ("backward",Build.cons (Build.add (Build.v "base") (Build.n 3)) (Build.singleton (Build.add (Build.v "base") (Build.n 1)))),
    ("normalA",Build.call "stripIsolated" [Build.v "a"]),("normalZ",Build.call "stripIsolated" [Build.v "z"]),
    ("next",Build.call "copyGame" [Build.v "g"])] (Build.scope "replacement" (Build.call "emptyRegion" []) updates)

def reply (status game : Expr) : Expr := .struct [] [status,game]

def actionBody : Expr := Id.run do
  let fail (status : Int) := reply (Build.n status) (Build.v "g")
  let join := Build.cond (Build.le (Build.n 0) (Build.v "actor")) (fail 200)
    (Build.cond (Build.and (Build.eq (Build.get (Build.v "g") 3) (Build.n 0)) (Build.eq (Build.len (Build.v "identity")) (Build.n 32)))
      (Build.bind "next" (Build.call "copyGame" [Build.v "g"]) (Build.seqs [Build.set (Build.v "next") 9 (Build.v "identity"),
        Build.set (Build.v "next") 3 (Build.n 1),Build.set (Build.v "next") 4 (Build.add (Build.get (Build.v "g") 4) (Build.n 1)),reply (Build.n 200) (Build.v "next")])) (fail 409))
  let move := Build.cond (Build.call "validSelection" [Build.v "g",Build.v "m"])
    (reply (Build.n 200) (Build.call "applySelection" [Build.v "g",Build.v "m"])) (fail 400)
  let resign := Build.bind "next" (Build.call "copyGame" [Build.v "g"]) (Build.seqs [Build.set (Build.v "next") 3 (Build.n 2),
    Build.set (Build.v "next") 5 (Build.sub (Build.n 1) (Build.v "actor")),Build.set (Build.v "next") 4 (Build.add (Build.get (Build.v "g") 4) (Build.n 1)),reply (Build.n 200) (Build.v "next")])
  let resignAllowed := Build.all [Build.eq (Build.get (Build.v "g") 3) (Build.n 1),
    Build.le (Build.n 0) (Build.v "actor"),Build.le (Build.v "actor") (Build.n 1)]
  let play := Build.cond (Build.eq (Build.v "expected") (Build.get (Build.v "g") 4))
    (Build.cond (Build.eq (Build.v "kind") (Build.n 3))
      (Build.cond resignAllowed resign (fail 403))
      (Build.cond (Build.call "mayPlay" [Build.get (Build.v "g") 3,Build.get (Build.v "g") 2,Build.v "actor",Build.v "expected",Build.get (Build.v "g") 4])
        (Build.cond (Build.eq (Build.v "kind") (Build.n 2)) move (fail 400)) (fail 403))) (fail 409)
  return Build.bind "actor" (Build.call "role" [Build.v "g",Build.v "identity"])
    (Build.cond (Build.eq (Build.v "kind") (Build.n 0)) (fail 200) (Build.cond (Build.eq (Build.v "kind") (Build.n 1)) join play))

def transitionFns : List Cangjie.Fn := [
  Build.fn "applySelection" [("g","Game"),("m","ListNode")] "Game" applyBody,
  Build.fn "gameAction" [("g","Game"),("identity","ListNode"),("kind","Int64"),("expected","Int64"),("m","ListNode")] "(Int64, Game)" actionBody ]

def rawFunctions := _root_.Cjr.LinkedList.program.fns ++ predicateFns ++ listFns ++ structureFns ++ selectionFns ++ boundaryFns ++ transitionFns

/-- Close earlier definitions as real CJR closures. Besides making the program
executable in the small-step interpreter, this supplies return-type information
to the existing layout-directed printer without altering the dependency. -/
def linkFunctions (defs : List Cangjie.Fn) : List Cangjie.Fn :=
  defs.foldl (fun linked f =>
    let body := linked.foldl (fun body dep =>
      subst dep.name (.recE (some dep.name) dep.arg dep.body) body) f.body
    linked ++ [{f with body}]) []

def functions := linkFunctions rawFunctions

def program : Cangjie.Prog := {
  classes := _root_.Cjr.LinkedList.program.classes ++ declarations
  fns := functions
  main := .val (.lit .unit) }

end Sprouts.Cjr.Engine
