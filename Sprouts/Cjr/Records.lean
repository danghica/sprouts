import Sprouts.Cjr.Layout

/-! Persistence Build.and public projection are CJR programs. The native adapter only
stores/loads opaque integer records Build.and encodes them as JSON Build.or decimal text. -/
namespace Sprouts.Cjr.Records
open _root_.Cjr
open Build

def encodeFns : List Cangjie.Fn := [
  Build.fn "encodeList" [("p","ListNode")] "ListNode" (Build.cons (Build.len (Build.v "p")) (Build.v "p")),
  Build.fn "encodeBoundaries" [("p","Boundary")] "ListNode"
    (Build.cond (Build.get (Build.v "p") 0)
      (Build.append (Build.call "encodeList" [Build.get (Build.v "p") 1]) (Build.call "encodeBoundaries" [Build.get (Build.v "p") 2])) Build.nil),
  Build.fn "encodeRegions" [("p","Region")] "ListNode"
    (Build.cond (Build.get (Build.v "p") 0)
      (Build.cons (Build.cond (Build.get (Build.v "p") 1) (Build.n 1) (Build.n 0))
        (Build.cons (Build.call "boundaryLength" [Build.get (Build.v "p") 2])
          (Build.append (Build.call "encodeBoundaries" [Build.get (Build.v "p") 2]) (Build.call "encodeRegions" [Build.get (Build.v "p") 3])))) Build.nil),
  Build.fn "encodeGame" [("g","Game")] "ListNode"
    (([Build.n 1,Build.get (Build.v "g") 2,Build.get (Build.v "g") 3,Build.get (Build.v "g") 4,Build.get (Build.v "g") 5,Build.get (Build.v "g") 6,Build.get (Build.v "g") 10]).foldr Build.cons
      (Build.append (Build.call "encodeList" [Build.get (Build.v "g") 0])
      (Build.append (Build.call "encodeList" [Build.get (Build.v "g") 7])
      (Build.append (Build.call "encodeList" [Build.get (Build.v "g") 8])
      (Build.append (Build.call "encodeList" [Build.get (Build.v "g") 9])
        (Build.cons (Build.call "regionLength" [Build.get (Build.v "g") 1]) (Build.call "encodeRegions" [Build.get (Build.v "g") 1]))))))),
  Build.fn "publicSnapshot" [("g","Game"),("identity","ListNode")] "ListNode"
    (([Build.get (Build.v "g") 2,Build.get (Build.v "g") 3,Build.get (Build.v "g") 4,Build.get (Build.v "g") 5,Build.get (Build.v "g") 6,Build.get (Build.v "g") 10,
      Build.call "role" [Build.v "g",Build.v "identity"]]).foldr Build.cons
      (Build.append (Build.call "encodeList" [Build.get (Build.v "g") 0])
        (Build.cons (Build.call "regionLength" [Build.get (Build.v "g") 1]) (Build.call "encodeRegions" [Build.get (Build.v "g") 1])))) ]

def readValue : Expr :=
  Build.bind "i" (.load (.offset (Build.v "cursor") (Build.n 0)))
  (Build.seqs [.store (.offset (Build.v "cursor") (Build.n 0)) (Build.add (Build.v "i") (Build.n 1)),
    Build.cond (Build.lt (Build.v "i") (Build.len (Build.v "data"))) (Build.item (Build.v "data") (Build.v "i"))
      (Build.seqs [.store (.offset (Build.v "cursor") (Build.n 1)) (Build.n 0),Build.n 0])])

def readCount : Expr := Build.bind "count" (Build.call "recordRead" [Build.v "data",Build.v "cursor"])
  (Build.cond (Build.and (Build.le (Build.n 0) (Build.v "count")) (Build.le (Build.v "count") (Build.v "maximum"))) (Build.v "count")
    (Build.seqs [.store (.offset (Build.v "cursor") (Build.n 1)) (Build.n 0),Build.n 0]))

def decoderFns : List Cangjie.Fn := [
  Build.fn "recordRead" [("data","ListNode"),("cursor","CPointer<Int64>")] "Int64" readValue,
  Build.fn "recordCount" [("data","ListNode"),("cursor","CPointer<Int64>"),("maximum","Int64")] "Int64" readCount,
  Build.fn "recordItems" [("data","ListNode"),("cursor","CPointer<Int64>"),("count","Int64")] "ListNode"
    (Build.cond (Build.le (Build.v "count") (Build.n 0)) Build.nil
      (Build.bind "x" (Build.call "recordRead" [Build.v "data",Build.v "cursor"])
        (Build.cons (Build.v "x") (Build.call "recordItems" [Build.v "data",Build.v "cursor",Build.sub (Build.v "count") (Build.n 1)])))),
  Build.fn "recordList" [("data","ListNode"),("cursor","CPointer<Int64>")] "ListNode"
    (Build.bind "count" (Build.call "recordCount" [Build.v "data",Build.v "cursor",Build.n 512])
      (Build.call "recordItems" [Build.v "data",Build.v "cursor",Build.v "count"])),
  Build.fn "recordBoundaries" [("data","ListNode"),("cursor","CPointer<Int64>"),("count","Int64")] "Boundary"
    (Build.cond (Build.le (Build.v "count") (Build.n 0)) (Build.call "emptyBoundary" [])
      (Build.bind "darts" (Build.call "recordList" [Build.v "data",Build.v "cursor"])
        (Engine.boundary (Build.v "darts") (Build.call "recordBoundaries" [Build.v "data",Build.v "cursor",Build.sub (Build.v "count") (Build.n 1)])))),
  Build.fn "recordRegions" [("data","ListNode"),("cursor","CPointer<Int64>"),("count","Int64")] "Region"
    (Build.cond (Build.le (Build.v "count") (Build.n 0)) (Build.call "emptyRegion" [])
      (Build.binds [("outside",Build.call "recordRead" [Build.v "data",Build.v "cursor"]),
        ("boundaryCount",Build.call "recordCount" [Build.v "data",Build.v "cursor",Build.n 6]),
        ("boundaries",Build.call "recordBoundaries" [Build.v "data",Build.v "cursor",Build.v "boundaryCount"])]
        (Engine.region (Build.eq (Build.v "outside") (Build.n 1)) (Build.v "boundaries")
          (Build.call "recordRegions" [Build.v "data",Build.v "cursor",Build.sub (Build.v "count") (Build.n 1)])))) ]

def decodeBody : Expr := Id.run do
  let read := Build.call "recordRead" [Build.v "data",Build.v "cursor"]
  let readList := Build.call "recordList" [Build.v "data",Build.v "cursor"]
  let valid := Build.all [Build.eq (Build.v "version") (Build.n 1),Build.eq (.load (.offset (Build.v "cursor") (Build.n 1))) (Build.n 1),
    Build.eq (.load (.offset (Build.v "cursor") (Build.n 0))) (Build.len (Build.v "data")),
    Build.le (Build.n 1) (Build.v "initial"),Build.le (Build.v "initial") (Build.n 6),Build.le (Build.v "initial") (Build.v "count"),Build.lt (Build.v "count") (Build.mul (Build.v "initial") (Build.n 4)),
    Build.eq (Build.len (Build.v "ds")) (Build.v "count"),Build.eq (Build.len (Build.v "history")) (Build.mul (Build.sub (Build.v "count") (Build.v "initial")) (Build.n 2)),
    Build.eq (Build.len (Build.v "seat1")) (Build.n 32),Build.or (Build.eq (Build.len (Build.v "seat2")) (Build.n 0)) (Build.eq (Build.len (Build.v "seat2")) (Build.n 32)),
    Build.le (Build.n 0) (Build.v "turn"),Build.le (Build.v "turn") (Build.n 1),Build.le (Build.n 0) (Build.v "phase"),Build.le (Build.v "phase") (Build.n 2),
    Build.le (Build.n 0) (Build.v "revision"),Build.le (Build.v "revision") (Build.n 64),Build.le (Build.n (-1)) (Build.v "winner"),Build.le (Build.v "winner") (Build.n 1)]
  return Build.bind "cursor" (.alloc (Build.n 2)) (Build.seqs [
    .store (.offset (Build.v "cursor") (Build.n 1)) (Build.n 1),
    Build.binds [("version",read),("turn",read),("phase",read),("revision",read),("winner",read),("initial",read),("count",read),
      ("ds",readList),("history",readList),("seat1",readList),("seat2",readList),
      ("regionCount",Build.call "recordCount" [Build.v "data",Build.v "cursor",Build.n 32]),
      ("rs",Build.call "recordRegions" [Build.v "data",Build.v "cursor",Build.v "regionCount"])]
      (Build.bind "valid" valid (Build.seqs [.free (Build.v "cursor"),
        .struct [] [Build.v "valid",Build.node [Build.v "ds",Build.v "rs",Build.v "turn",Build.v "phase",Build.v "revision",Build.v "winner",Build.v "initial",Build.v "history",Build.v "seat1",Build.v "seat2",Build.v "count"]]]))])

def functions := encodeFns ++ decoderFns ++ [
  Build.fn "decodeGame" [("data","ListNode")] "(Bool, Game)" decodeBody,
  Build.fn "newGameRequest" [("spots","Int64"),("identity","ListNode")] "(Bool, Game)"
    (Build.bind "valid" (Build.all [Build.le (Build.n 1) (Build.v "spots"),Build.le (Build.v "spots") (Build.n 6),Build.eq (Build.len (Build.v "identity")) (Build.n 32)])
      (.struct [] [Build.v "valid",Build.call "createGame" [Build.cond (Build.v "valid") (Build.v "spots") (Build.n 1),Build.v "identity"]])) ]

def program : Cangjie.Prog := { Layout.program with fns := Engine.linkFunctions (Engine.rawFunctions ++ Layout.functions ++ functions) }

end Sprouts.Cjr.Records
