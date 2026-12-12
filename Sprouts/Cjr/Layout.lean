import Sprouts.Cjr.Engine

/-! Integer planar drawing, implemented entirely as CJR expressions.
Rotation-system triangulation and shift placement follow Chrobak--Payne;
NetworkX's BSD implementation informed the construction (see THIRD_PARTY.md).
The fixed frame and temporary bridges preserve the specified exterior/nesting.
This module is executable code; general layout correctness is not yet proved. -/
namespace Sprouts.Cjr.Layout
open _root_.Cjr
open Build

def read (p i : Expr) : Expr := Build.cond
  (Build.and (Build.le (Build.n 0) i) (Build.lt i (Build.get p 1)))
  (.load (.offset (Build.get p 0) i)) (Build.n 0)
def write (p i x : Expr) : Expr := Build.cond
  (Build.and (Build.le (Build.n 0) i) (Build.lt i (Build.get p 1)))
  (.store (.offset (Build.get p 0) i) x) Build.unit
def cell (u w : Expr) := Build.add (Build.mul u (Build.n 128)) w
def next (p u w : Expr) := Build.sub (read p (cell u w)) (Build.n 1)
def putNext (p u w x : Expr) := write p (cell u w) (Build.add x (Build.n 1))
def bump (name : String) := Build.assign name (Build.add (Build.v name) (Build.n 1))
def pointer := "Vector"

def vectorDecl : Cangjie.Decl := ⟨"Vector",[("cells","CPointer<Int64>"),("capacity","Int64")]⟩

def basicFns : List Cangjie.Fn := [
  Build.fn "newVector" [("size","Int64")] "Vector" (Build.node [.alloc (Build.v "size"),Build.v "size"]),
  Build.fn "freeVector" [("p","Vector")] "Unit" (.free (Build.get (Build.v "p") 0)),
  Build.fn "listContains" [("p","ListNode"),("x","Int64")] "Bool"
    (Build.cond (Build.get (Build.v "p") 0) (Build.or (Build.eq (Build.get (Build.v "p") 1) (Build.v "x"))
      (Build.call "listContains" [Build.get (Build.v "p") 2,Build.v "x"])) (Build.b false)),
  Build.fn "layoutBoundary" [("g","Game"),("ds","ListNode")] "ListNode"
    (Build.cond (Build.get (Build.v "ds") 0)
      (Build.bind "d" (Build.get (Build.v "ds") 1)
        (Build.cond (Build.lt (Build.v "d") (Build.n 0)) (Build.singleton (Build.call "dartSource" [Build.v "g",Build.v "d"]))
          (Build.cons (Build.call "dartSource" [Build.v "g",Build.v "d"])
            (Build.cons (Build.add (Build.get (Build.v "g") 10) (Build.div (Build.v "d") (Build.n 2)))
              (Build.call "layoutBoundary" [Build.v "g",Build.get (Build.v "ds") 2]))))) Build.nil),
  Build.fn "closedWalk" [("p","ListNode")] "ListNode"
    (Build.cond (Build.le (Build.len (Build.v "p")) (Build.n 1)) (Build.v "p") (Build.append (Build.v "p") (Build.singleton (Build.item (Build.v "p") (Build.n 0))))),
  Build.fn "rotationPrevious" [("matrix",pointer),("u","Int64"),("w","Int64"),("size","Int64")] "Int64"
    (Build.scopes [("i",Build.n 0),("answer",Build.n (-1))] (Build.seqs [
      Build.loop (Build.lt (Build.v "i") (Build.v "size")) (Build.seqs [Build.cond (Build.eq (next (Build.v "matrix") (Build.v "u") (Build.v "i")) (Build.v "w"))
        (Build.assign "answer" (Build.v "i")) Build.unit,bump "i"]),Build.v "answer"])),
  Build.fn "insertDiagonal" [("matrix",pointer),("u","Int64"),("middle","Int64"),("w","Int64"),("size","Int64")] "Unit"
    (Build.bind "previous" (Build.call "rotationPrevious" [Build.v "matrix",Build.v "u",Build.v "middle",Build.v "size"])
    (Build.bind "after" (next (Build.v "matrix") (Build.v "w") (Build.v "middle")) (Build.seqs [
      putNext (Build.v "matrix") (Build.v "u") (Build.v "previous") (Build.v "w"),
      putNext (Build.v "matrix") (Build.v "u") (Build.v "w") (Build.v "middle"),
      putNext (Build.v "matrix") (Build.v "w") (Build.v "middle") (Build.v "u"),
      putNext (Build.v "matrix") (Build.v "w") (Build.v "u") (Build.v "after")]))),
  Build.fn "installWalk" [("matrix",pointer),("walk","ListNode")] "Unit"
    (Build.scope "i" (Build.n 0) (Build.loop (Build.lt (Build.v "i") (Build.len (Build.v "walk")))
      (Build.seqs [putNext (Build.v "matrix")
        (Build.item (Build.v "walk") (Build.rem (Build.add (Build.v "i") (Build.n 1)) (Build.len (Build.v "walk"))))
        (Build.item (Build.v "walk") (Build.v "i"))
        (Build.item (Build.v "walk") (Build.rem (Build.add (Build.v "i") (Build.n 2)) (Build.len (Build.v "walk")))),bump "i"]))) ]

def buildEmbeddingBody : Expr := Id.run do
  let merge := Build.binds [("other",Build.call "layoutBoundary" [Build.v "g",Build.get (Build.v "bs") 1]),("bridge",read (Build.v "info") (Build.n 0))]
    (Build.seqs [Build.assign "walk" (Build.append (Build.call "closedWalk" [Build.v "walk"])
      (Build.cons (Build.v "bridge") (Build.append (Build.call "closedWalk" [Build.v "other"]) (Build.singleton (Build.v "bridge"))))),
      write (Build.v "info") (Build.n 0) (Build.add (Build.v "bridge") (Build.n 1)),Build.assign "bs" (Build.get (Build.v "bs") 2)])
  let face := Build.scopes [("bs",Build.get (Build.v "fs") 2),("walk",Build.nil)] (Build.seqs [
    Build.cond (Build.get (Build.v "fs") 1)
      (Build.assign "walk" (Build.cons (Build.v "frame") (Build.cons (Build.add (Build.v "frame") (Build.n 2)) (Build.singleton (Build.add (Build.v "frame") (Build.n 1))))))
      (Build.seqs [Build.assign "walk" (Build.call "layoutBoundary" [Build.v "g",Build.get (Build.v "bs") 1]),Build.assign "bs" (Build.get (Build.v "bs") 2)]),
    Build.loop (Build.get (Build.v "bs") 0) merge,Build.call "installWalk" [Build.v "matrix",Build.v "walk"],Build.assign "fs" (Build.get (Build.v "fs") 3)])
  return Build.bind "frame" (Build.add (Build.get (Build.v "g") 10) (Build.len (Build.get (Build.v "g") 7)))
    (Build.scope "fs" (Build.get (Build.v "g") 1) (Build.seqs [
      write (Build.v "info") (Build.n 0) (Build.add (Build.v "frame") (Build.n 3)),
      Build.call "installWalk" [Build.v "matrix",Build.cons (Build.v "frame") (Build.cons (Build.add (Build.v "frame") (Build.n 1)) (Build.singleton (Build.add (Build.v "frame") (Build.n 2))))],
      Build.loop (Build.get (Build.v "fs") 0) face]))

def biconnectBody : Expr := Id.run do
  let stepBody := Build.seqs [
    Build.cond (Build.call "listContains" [Build.v "face",Build.v "w"])
      (Build.seqs [Build.call "insertDiagonal" [Build.v "matrix",Build.v "u",Build.v "w",Build.v "z",Build.v "size"],
        write (Build.v "seen") (cell (Build.v "w") (Build.v "z")) (Build.n 1),
        write (Build.v "seen") (cell (Build.v "z") (Build.v "u")) (Build.n 1),Build.assign "w" (Build.v "u")])
      (Build.assign "face" (Build.cons (Build.v "w") (Build.v "face"))),
    Build.assign "u" (Build.v "w"),Build.assign "w" (Build.v "z"),Build.assign "z" (next (Build.v "matrix") (Build.v "w") (Build.v "u")),
    write (Build.v "seen") (cell (Build.v "u") (Build.v "w")) (Build.n 1),bump "steps"]
  return Build.scopes [("u",Build.v "start"),("w",Build.v "following"),("z",next (Build.v "matrix") (Build.v "following") (Build.v "start")),
    ("face",Build.singleton (Build.v "start")),("steps",Build.n 0)] (Build.seqs [
      write (Build.v "seen") (cell (Build.v "u") (Build.v "w")) (Build.n 1),
      Build.loop (Build.and (Build.lt (Build.v "steps") (Build.n 16384))
        (Build.or (Build.neg (Build.eq (Build.v "w") (Build.v "start"))) (Build.neg (Build.eq (Build.v "z") (Build.v "following"))))) stepBody,
      Build.call "reverse" [Build.v "face"]])

def triangulateBody : Expr :=
  Build.scopes [("u",Build.item (Build.v "face") (Build.n 0)),("w",Build.item (Build.v "face") (Build.n 1)),
    ("z",next (Build.v "matrix") (Build.v "w") (Build.v "u")),
    ("q",next (Build.v "matrix") (Build.v "z") (Build.v "w")),("steps",Build.n 0)]
    (Build.loop (Build.and (Build.neg (Build.eq (Build.v "u") (Build.v "q"))) (Build.lt (Build.v "steps") (Build.n 16384))) (Build.seqs [
      Build.cond (Build.le (Build.n 0) (next (Build.v "matrix") (Build.v "u") (Build.v "z")))
        (Build.assign "u" (Build.v "w")) (Build.call "insertDiagonal" [Build.v "matrix",Build.v "u",Build.v "w",Build.v "z",Build.v "size"]),
      Build.assign "w" (Build.v "z"),Build.assign "z" (Build.v "q"),Build.assign "q" (next (Build.v "matrix") (Build.v "z") (Build.v "w")),bump "steps"]))

def triangulateAllBody : Expr := Id.run do
  let visit := Build.cond (Build.and (Build.le (Build.n 0) (next (Build.v "matrix") (Build.v "u") (Build.v "w")))
    (Build.eq (read (Build.v "seen") (cell (Build.v "u") (Build.v "w"))) (Build.n 0)))
    (Build.bind "face" (Build.call "makeBiconnected" [Build.v "matrix",Build.v "seen",Build.v "u",Build.v "w",Build.v "size"])
      (Build.assign "faces" (Engine.boundary (Build.v "face") (Build.v "faces")))) Build.unit
  let exterior := Build.all [Build.eq (Build.len (Build.get (Build.v "faces") 1)) (Build.n 3),
    Build.call "listContains" [Build.get (Build.v "faces") 1,Build.v "frame"],
    Build.call "listContains" [Build.get (Build.v "faces") 1,Build.add (Build.v "frame") (Build.n 1)],
    Build.call "listContains" [Build.get (Build.v "faces") 1,Build.add (Build.v "frame") (Build.n 2)]]
  return Build.scopes [("u",Build.n 0),("faces",Build.call "emptyBoundary" [])] (Build.seqs [
    Build.loop (Build.lt (Build.v "u") (Build.v "size")) (Build.scope "w" (Build.n 0) (Build.seqs [
      Build.loop (Build.lt (Build.v "w") (Build.v "size")) (Build.seqs [visit,bump "w"]),bump "u"])),
    Build.loop (Build.get (Build.v "faces") 0) (Build.seqs [
      Build.cond exterior Build.unit (Build.call "triangulateFace" [Build.v "matrix",Build.get (Build.v "faces") 1,Build.v "size"]),
      Build.assign "faces" (Build.get (Build.v "faces") 2)])])

def canonicalBody : Expr := Id.run do
  let testCandidate := Build.binds [("candidate",Build.item (Build.v "path") (Build.v "i"))]
    (Build.scopes [("j",Build.n 0),("degree",Build.n 0)] (Build.seqs [
      Build.loop (Build.lt (Build.v "j") (Build.len (Build.v "path"))) (Build.seqs [
        Build.cond (Build.le (Build.n 0) (next (Build.v "matrix") (Build.v "candidate") (Build.item (Build.v "path") (Build.v "j"))))
          (bump "degree") Build.unit,bump "j"]),
      Build.cond (Build.eq (Build.v "degree") (Build.n 2)) (Build.assign "chosen" (Build.v "i")) Build.unit,bump "i"]))
  let collect := Build.seqs [
    Build.assign "atNeighbor" (next (Build.v "matrix") (Build.v "vertex") (Build.v "atNeighbor")),
    Build.cond (Build.eq (read (Build.v "removed") (Build.v "atNeighbor")) (Build.n 0))
      (Build.assign "neighbors" (Build.cons (Build.v "atNeighbor") (Build.v "neighbors"))) Build.unit,bump "walkSteps"]
  let remove := Build.binds [("vertex",Build.item (Build.v "path") (Build.v "chosen")),
    ("left",Build.item (Build.v "path") (Build.sub (Build.v "chosen") (Build.n 1))),
    ("right",Build.item (Build.v "path") (Build.add (Build.v "chosen") (Build.n 1)))]
    (Build.scopes [("neighbors",Build.singleton (Build.v "left")),("atNeighbor",Build.v "left"),("walkSteps",Build.n 0)] (Build.seqs [
      Build.loop (Build.and (Build.neg (Build.eq (Build.v "atNeighbor") (Build.v "right"))) (Build.lt (Build.v "walkSteps") (Build.n 128))) collect,
      Build.assign "neighbors" (Build.call "reverse" [Build.v "neighbors"]),
      Build.assign "order" (Build.node [Build.b true,Build.v "neighbors",Build.v "order",Build.v "vertex"]),
      write (Build.v "removed") (Build.v "vertex") (Build.n 1),
      Build.assign "path" (Build.append (Build.call "listTake" [Build.v "path",Build.sub (Build.v "chosen") (Build.n 1)])
        (Build.append (Build.v "neighbors") (Build.call "listDrop" [Build.v "path",Build.add (Build.v "chosen") (Build.n 2)]))),
      bump "k"]))
  return Build.scopes [("path",Build.cons (Build.v "frame") (Build.cons (Build.add (Build.v "frame") (Build.n 2)) (Build.singleton (Build.add (Build.v "frame") (Build.n 1))))),
    ("order",Build.call "emptyBoundary" []),("k",Build.n 3),("ok",Build.b true)] (Build.seqs [
      Build.loop (Build.and (Build.lt (Build.v "k") (Build.v "size")) (Build.v "ok"))
        (Build.scopes [("i",Build.n 1),("chosen",Build.n (-1))] (Build.seqs [
          Build.loop (Build.and (Build.lt (Build.add (Build.v "i") (Build.n 1)) (Build.len (Build.v "path"))) (Build.lt (Build.v "chosen") (Build.n 0))) testCandidate,
          Build.cond (Build.lt (Build.v "chosen") (Build.n 0)) (Build.assign "ok" (Build.b false)) remove])),
      write (Build.v "info") (Build.n 1) (Build.item (Build.v "path") (Build.n 1)),
      write (Build.v "info") (Build.n 2) (Build.cond (Build.v "ok") (Build.n 1) (Build.n 0)),Build.v "order"])

def placeBody : Expr := Id.run do
  let insert := Build.binds [("ns",Build.get (Build.v "cursor") 1),("vertex",Build.get (Build.v "cursor") 3),
    ("wp",Build.item (Build.v "ns") (Build.n 0)),("wp1",Build.item (Build.v "ns") (Build.n 1)),
    ("wq",Build.item (Build.v "ns") (Build.sub (Build.len (Build.v "ns")) (Build.n 1))),
    ("wq1",Build.item (Build.v "ns") (Build.sub (Build.len (Build.v "ns")) (Build.n 2)))]
    (Build.scopes [("sum",Build.n 0),("scan",Build.get (Build.v "ns") 2)] (Build.seqs [
      write (Build.v "dx") (Build.v "wp1") (Build.add (read (Build.v "dx") (Build.v "wp1")) (Build.n 1)),
      write (Build.v "dx") (Build.v "wq") (Build.add (read (Build.v "dx") (Build.v "wq")) (Build.n 1)),
      Build.loop (Build.get (Build.v "scan") 0) (Build.seqs [Build.assign "sum" (Build.add (Build.v "sum") (read (Build.v "dx") (Build.get (Build.v "scan") 1))),Build.assign "scan" (Build.get (Build.v "scan") 2)]),
      write (Build.v "dx") (Build.v "vertex") (Build.div (Build.add (Build.sub (Build.v "sum") (read (Build.v "ys") (Build.v "wp"))) (read (Build.v "ys") (Build.v "wq"))) (Build.n 2)),
      write (Build.v "ys") (Build.v "vertex") (Build.div (Build.add (Build.add (read (Build.v "ys") (Build.v "wp")) (Build.v "sum")) (read (Build.v "ys") (Build.v "wq"))) (Build.n 2)),
      write (Build.v "dx") (Build.v "wq") (Build.sub (Build.v "sum") (read (Build.v "dx") (Build.v "vertex"))),
      write (Build.v "rightTree") (Build.v "wp") (Build.add (Build.v "vertex") (Build.n 1)),
      write (Build.v "rightTree") (Build.v "vertex") (Build.add (Build.v "wq") (Build.n 1)),
      Build.cond (Build.lt (Build.n 2) (Build.len (Build.v "ns"))) (Build.seqs [
        write (Build.v "dx") (Build.v "wp1") (Build.sub (read (Build.v "dx") (Build.v "wp1")) (read (Build.v "dx") (Build.v "vertex"))),
        write (Build.v "leftTree") (Build.v "vertex") (Build.add (Build.v "wp1") (Build.n 1)),
        write (Build.v "rightTree") (Build.v "wq1") (Build.n 0)]) Build.unit,
      Build.assign "cursor" (Build.get (Build.v "cursor") 2)]))
  let child (tree : String) := Build.bind (tree ++ "Child") (Build.sub (read (Build.v tree) (Build.v "parent")) (Build.n 1))
    (Build.cond (Build.le (Build.n 0) (Build.v (tree ++ "Child"))) (Build.seqs [
      write (Build.v "xs") (Build.v (tree ++ "Child")) (Build.add (read (Build.v "xs") (Build.v "parent")) (read (Build.v "dx") (Build.v (tree ++ "Child")))),
      Build.assign "stack" (Build.cons (Build.v (tree ++ "Child")) (Build.v "stack"))]) Build.unit)
  return Build.scope "cursor" (Build.v "order") $ Build.binds [("v2",Build.add (Build.v "frame") (Build.n 1)),("v3",read (Build.v "info") (Build.n 1))] (Build.seqs [
    write (Build.v "rightTree") (Build.v "frame") (Build.add (Build.v "v3") (Build.n 1)),
    write (Build.v "rightTree") (Build.v "v3") (Build.add (Build.v "v2") (Build.n 1)),
    write (Build.v "dx") (Build.v "v2") (Build.n 1),write (Build.v "dx") (Build.v "v3") (Build.n 1),write (Build.v "ys") (Build.v "v3") (Build.n 1),
    Build.loop (Build.get (Build.v "cursor") 0) insert,
    Build.scopes [("stack",Build.singleton (Build.v "frame")),("treeSteps",Build.n 0)]
      (Build.loop (Build.and (Build.get (Build.v "stack") 0) (Build.lt (Build.v "treeSteps") (Build.n 128)))
        (Build.bind "parent" (Build.get (Build.v "stack") 1) (Build.seqs [Build.assign "stack" (Build.get (Build.v "stack") 2),child "leftTree",child "rightTree",bump "treeSteps"])))])

def drawingBody : Expr := Id.run do
  let emitEdge := Build.binds [("u",Build.call "dartSource" [Build.v "g",Build.mul (Build.v "i") (Build.n 2)]),
    ("w",Build.call "dartSource" [Build.v "g",Build.add (Build.mul (Build.v "i") (Build.n 2)) (Build.n 1)]),
    ("middle",Build.add (Build.get (Build.v "g") 10) (Build.v "i"))]
    (Build.seqs [Build.assign "result" (Build.cons (read (Build.v "ys") (Build.v "middle"))
      (Build.cons (read (Build.v "xs") (Build.v "middle")) (Build.cons (Build.v "w") (Build.cons (Build.v "u") (Build.v "result"))))),bump "i"])
  let result := Build.scopes [("result",Build.cons (Build.v "edges") (Build.singleton (Build.get (Build.v "g") 10))),("i",Build.n 0)] (Build.seqs [
    Build.loop (Build.lt (Build.v "i") (Build.get (Build.v "g") 10)) (Build.seqs [
      Build.assign "result" (Build.cons (read (Build.v "ys") (Build.v "i")) (Build.cons (read (Build.v "xs") (Build.v "i")) (Build.v "result"))),bump "i"]),
    Build.assign "i" (Build.n 0),Build.loop (Build.lt (Build.v "i") (Build.v "edges")) emitEdge,Build.call "reverse" [Build.v "result"]])
  let allocations : List (String × Int) := [("matrix",16384),("seen",16384),("removed",128),("info",4),
    ("dx",128),("xs",128),("ys",128),("leftTree",128),("rightTree",128)]
  let run := Build.binds [("edges",Build.len (Build.get (Build.v "g") 7)),("frame",Build.add (Build.get (Build.v "g") 10) (Build.v "edges"))]
    (Build.seqs [Build.call "buildEmbedding" [Build.v "g",Build.v "matrix",Build.v "info"],
      Build.bind "size" (read (Build.v "info") (Build.n 0)) (Build.seqs [
        Build.call "triangulateAll" [Build.v "matrix",Build.v "seen",Build.v "size",Build.v "frame"],
        Build.bind "order" (Build.call "canonicalOrder" [Build.v "matrix",Build.v "removed",Build.v "size",Build.v "frame",Build.v "info"])
          (Build.seqs [Build.call "placeVertices" [Build.v "order",Build.v "frame",Build.v "info",Build.v "dx",Build.v "xs",Build.v "ys",Build.v "leftTree",Build.v "rightTree"],
            Build.cond (Build.eq (read (Build.v "info") (Build.n 2)) (Build.n 1)) result Build.nil])])])
  return Build.binds (allocations.map (fun (name,size) => (name,Build.call "newVector" [Build.n size])))
    (Build.bind "drawing" run (Build.seqs ((allocations.map (fun (name,_) => Build.call "freeVector" [Build.v name])) ++ [Build.v "drawing"])))

def drawingFns : List Cangjie.Fn := basicFns ++ [
  Build.fn "buildEmbedding" [("g","Game"),("matrix",pointer),("info",pointer)] "Unit" buildEmbeddingBody,
  Build.fn "makeBiconnected" [("matrix",pointer),("seen",pointer),("start","Int64"),("following","Int64"),("size","Int64")] "ListNode" biconnectBody,
  Build.fn "triangulateFace" [("matrix",pointer),("face","ListNode"),("size","Int64")] "Unit" triangulateBody,
  Build.fn "triangulateAll" [("matrix",pointer),("seen",pointer),("size","Int64"),("frame","Int64")] "Unit" triangulateAllBody,
  Build.fn "canonicalOrder" [("matrix",pointer),("removed",pointer),("size","Int64"),("frame","Int64"),("info",pointer)] "Boundary" canonicalBody,
  Build.fn "placeVertices" [("order","Boundary"),("frame","Int64"),("info",pointer),("dx",pointer),("xs",pointer),("ys",pointer),("leftTree",pointer),("rightTree",pointer)] "Unit" placeBody,
  Build.fn "drawGame" [("g","Game")] "ListNode" drawingBody ]

def segmentBody : Expr := Id.run do
  let point (id : Expr) (axis : Int) := Build.item (Build.v "drawing") (Build.add (Build.n (2+axis)) (Build.mul id (Build.n 2)))
  let numbers (xs : List Expr) := xs.foldr Build.cons Build.nil
  return Build.binds [("count",Build.item (Build.v "drawing") (Build.n 0)),
    ("edge",Build.div (Build.v "index") (Build.n 2)),
    ("offset",Build.add (Build.add (Build.n 2) (Build.mul (Build.v "count") (Build.n 2))) (Build.mul (Build.v "edge") (Build.n 4))),
    ("u",Build.item (Build.v "drawing") (Build.v "offset")),
    ("w",Build.item (Build.v "drawing") (Build.add (Build.v "offset") (Build.n 1))),
    ("mx",Build.item (Build.v "drawing") (Build.add (Build.v "offset") (Build.n 2))),
    ("my",Build.item (Build.v "drawing") (Build.add (Build.v "offset") (Build.n 3))),
    ("mid",Build.add (Build.v "count") (Build.v "edge"))]
    (Build.cond (Build.eq (Build.rem (Build.v "index") (Build.n 2)) (Build.n 0))
      (numbers [point (Build.v "u") 0,point (Build.v "u") 1,Build.v "mx",Build.v "my",Build.v "u",Build.v "mid"])
      (numbers [Build.v "mx",Build.v "my",point (Build.v "w") 0,point (Build.v "w") 1,Build.v "mid",Build.v "w"]))

def compatibleBody : Expr := Id.run do
  let x (name : String) (i : Int) := Build.item (Build.v name) (Build.n i)
  let rays (o a b : Int) := Build.call "raysSafe" [x "a" o,x "a" (o+1),x "a" a,x "a" (a+1),x "z" b,x "z" (b+1)]
  return Build.cond (Build.eq (x "a" 4) (x "z" 4)) (rays 0 2 2)
    (Build.cond (Build.eq (x "a" 4) (x "z" 5)) (rays 0 2 0)
      (Build.cond (Build.eq (x "a" 5) (x "z" 4)) (rays 2 0 2)
        (Build.cond (Build.eq (x "a" 5) (x "z" 5)) (rays 2 0 0)
          (Build.call "segmentsSeparated" ([0,1,2,3].map (x "a") ++ [0,1,2,3].map (x "z"))))))

def validateBody : Expr := Id.run do
  let d := Build.v "drawing"
  let x (i : Expr) (axis : Int) := Build.item d (Build.add (Build.n (2+axis)) (Build.mul i (Build.n 2)))
  let reject (condition : Expr) := Build.cond condition (Build.assign "valid" (Build.b false)) Build.unit
  let pair := Build.seqs [reject (Build.and (Build.eq (x (Build.v "i") 0) (x (Build.v "j") 0))
    (Build.eq (x (Build.v "i") 1) (x (Build.v "j") 1))),bump "j"]
  let pointCheck := Build.cond (Build.and
    (Build.neg (Build.eq (Build.v "j") (Build.item (Build.v "a") (Build.n 4))))
    (Build.neg (Build.eq (Build.v "j") (Build.item (Build.v "a") (Build.n 5)))))
    (reject (Build.call "pointOnSegment" (([0,1,2,3].map (fun i => Build.item (Build.v "a") (Build.n i))) ++
      [x (Build.v "j") 0,x (Build.v "j") 1]))) Build.unit
  let segmentCheck := Build.bind "a" (Build.call "drawingSegment" [d,Build.v "i"])
    (Build.seqs [reject (Build.neg (Build.and
      (Build.eq (Build.item (Build.v "a") (Build.n 4)) (Build.cond (Build.eq (Build.rem (Build.v "i") (Build.n 2)) (Build.n 0))
        (Build.call "dartSource" [Build.v "g",Build.v "i"]) (Build.add (Build.v "count") (Build.div (Build.v "i") (Build.n 2)))))
      (Build.eq (Build.item (Build.v "a") (Build.n 5)) (Build.cond (Build.eq (Build.rem (Build.v "i") (Build.n 2)) (Build.n 0))
        (Build.add (Build.v "count") (Build.div (Build.v "i") (Build.n 2))) (Build.call "dartSource" [Build.v "g",Build.v "i"]))))),
      reject (Build.and (Build.eq (Build.item (Build.v "a") (Build.n 0)) (Build.item (Build.v "a") (Build.n 2)))
      (Build.eq (Build.item (Build.v "a") (Build.n 1)) (Build.item (Build.v "a") (Build.n 3)))),
      Build.scope "j" (Build.n 0) (Build.loop (Build.lt (Build.v "j") (Build.v "count")) (Build.seqs [pointCheck,bump "j"])),
      Build.scope "pairIndex" (Build.n 0) (Build.loop (Build.lt (Build.v "pairIndex") (Build.v "i")) (Build.seqs [
        reject (Build.neg (Build.call "segmentsCompatible" [Build.v "a",Build.call "drawingSegment" [d,Build.v "pairIndex"]])),bump "pairIndex"])),bump "i"])
  let check := Build.scopes [("valid",Build.b true),("scan",d),("i",Build.n 0)] (Build.seqs [
    Build.loop (Build.get (Build.v "scan") 0) (Build.seqs [
      reject (Build.or (Build.lt (Build.get (Build.v "scan") 1) (Build.n 0)) (Build.lt (Build.n 256) (Build.get (Build.v "scan") 1))),
      Build.assign "scan" (Build.get (Build.v "scan") 2)]),
    Build.cond (Build.v "valid") (Build.seqs [
      Build.loop (Build.lt (Build.v "i") (Build.v "count")) (Build.scope "j" (Build.n 0) (Build.seqs [
        Build.loop (Build.lt (Build.v "j") (Build.v "i")) pair,bump "i"])),
      Build.assign "i" (Build.n 0),Build.loop (Build.lt (Build.v "i") (Build.mul (Build.v "edges") (Build.n 2))) segmentCheck,
      Build.v "valid"]) (Build.b false)])
  return Build.binds [("count",Build.get (Build.v "g") 10),("edges",Build.len (Build.get (Build.v "g") 7))]
    (Build.cond (Build.all [Build.eq (Build.item d (Build.n 0)) (Build.v "count"),Build.eq (Build.item d (Build.n 1)) (Build.v "edges"),
      Build.eq (Build.len d) (Build.add (Build.add (Build.n 2) (Build.mul (Build.v "count") (Build.n 2))) (Build.mul (Build.v "edges") (Build.n 4)))]) check (Build.b false))

def verificationFns : List Cangjie.Fn := [
  Build.fn "drawingSegment" [("drawing","ListNode"),("index","Int64")] "ListNode" segmentBody,
  Build.fn "segmentsCompatible" [("a","ListNode"),("z","ListNode")] "Bool" compatibleBody,
  Build.fn "validateDrawing" [("g","Game"),("drawing","ListNode")] "Bool" validateBody,
  Build.fn "checkedDrawing" [("g","Game")] "ListNode" (Build.bind "drawing" (Build.call "drawGame" [Build.v "g"])
    (Build.cond (Build.call "validateDrawing" [Build.v "g",Build.v "drawing"]) (Build.v "drawing") Build.nil)) ]

def functions := drawingFns ++ verificationFns

def program : Cangjie.Prog := { Engine.program with
  classes := Engine.program.classes ++ [vectorDecl]
  fns := Engine.linkFunctions (Engine.rawFunctions ++ functions) }

end Sprouts.Cjr.Layout
