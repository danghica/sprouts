import Sprouts.Cjr.Engine

namespace Sprouts.Cjr
open _root_.Cjr

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def exportedCall (name : String) (arity : Nat) (test : Test) (xs : List Int) : Expr :=
  let f := Engine.predicateFn name arity test
  .app (.val (.recE (some name) f.arg f.body)) (.val (pack xs))

theorem exported_capacity_unfold (u v du dv : Int) (s : State) :
    Steps (exportedCall "capacity" 4 capacity [u,v,du,dv]) s
      (capacity.code (.struct [] ([u,v,du,dv].map (fun x => Expr.val (iv x))))) s := by
  apply Steps.cons (by rfl)
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  exact .refl

theorem exported_capacity_correct (u v du dv : Int) (s : State) :
    ∃ result : Bool, Evaluates (exportedCall "capacity" 4 capacity [u,v,du,dv]) s (bv result) s ∧
      (result = true ↔ Capacity u v du dv) := by
  refine ⟨_,steps_trans (exported_capacity_unfold u v du dv s) ?_,capacity_spec u v du dv⟩
  exact capacity.code_correct_with_args [u,v,du,dv] capacity_valid (literal_pack [u,v,du,dv] s)

theorem exported_capacity_board_rule (hb : BoardWF b) (he : EndpointsExist b m) (s : State) :
    ∃ result : Bool,
      Evaluates (exportedCall "capacity" 4 capacity [(m.source : Int),(m.target : Int),
        (degree b m.source : Int),(degree b m.target : Int)]) s (bv result) s ∧
      (result = true ↔ HasCapacity b m) := by
  obtain ⟨result, hr, hs⟩ := exported_capacity_correct m.source m.target
    (degree b m.source) (degree b m.target) s
  refine ⟨result, hr, hs.trans ?_⟩
  exact (capacity_spec _ _ _ _).symm.trans (capacity_board_rule hb he)

theorem exported_pointOnSegment_unfold (ax ay bx by_ px py : Int) (s : State) :
    Steps (exportedCall "pointOnSegment" 6 pointOnSegment [ax,ay,bx,by_,px,py]) s
      (pointOnSegment.code (.struct [] ([ax,ay,bx,by_,px,py].map (fun x => Expr.val (iv x))))) s := by
  apply Steps.cons (by rfl)
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  exact .refl

theorem exported_pointOnSegment_correct (ax ay bx by_ px py : Int) (s : State) :
    ∃ result : Bool,
      Evaluates (exportedCall "pointOnSegment" 6 pointOnSegment [ax,ay,bx,by_,px,py]) s (bv result) s ∧
      (result = true ↔ Geometry.OnSegment (gridPoint ax ay) (gridPoint bx by_) (gridPoint px py)) := by
  refine ⟨_,steps_trans (exported_pointOnSegment_unfold ax ay bx by_ px py s) ?_,
    pointOnSegment_spec ax ay bx by_ px py⟩
  exact pointOnSegment.code_correct_with_args [ax,ay,bx,by_,px,py] pointOnSegment_valid (literal_pack [ax,ay,bx,by_,px,py] s)

theorem exported_mayPlay_unfold (phase turn actor expected revision : Int) (s : State) :
    Steps (exportedCall "mayPlay" 5 mayPlay [phase,turn,actor,expected,revision]) s
      (mayPlay.code (.struct [] ([phase,turn,actor,expected,revision].map (fun x => Expr.val (iv x))))) s := by
  apply Steps.cons (by rfl)
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  exact .refl

theorem exported_mayPlay_correct (phase turn actor expected revision : Int) (s : State) :
    ∃ result : Bool,
      Evaluates (exportedCall "mayPlay" 5 mayPlay [phase,turn,actor,expected,revision]) s (bv result) s ∧
      (result = true ↔ MayPlay phase turn actor expected revision) := by
  refine ⟨_,steps_trans (exported_mayPlay_unfold phase turn actor expected revision s) ?_,
    mayPlay_spec phase turn actor expected revision⟩
  exact mayPlay.code_correct_with_args [phase,turn,actor,expected,revision] mayPlay_valid (literal_pack [phase,turn,actor,expected,revision] s)

theorem exported_segmentsSeparated_unfold (ax ay bx by_ cx cy dx dy : Int) (s : State) :
    Steps (exportedCall "segmentsSeparated" 8 segmentsSeparated [ax,ay,bx,by_,cx,cy,dx,dy]) s
      (segmentsSeparated.code (.struct [] ([ax,ay,bx,by_,cx,cy,dx,dy].map (fun x => Expr.val (iv x))))) s := by
  apply Steps.cons (by rfl)
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  exact .refl

theorem exported_segmentsSeparated_correct (ax ay bx by_ cx cy dx dy : Int) (s : State) :
    ∃ result : Bool,
      Evaluates (exportedCall "segmentsSeparated" 8 segmentsSeparated [ax,ay,bx,by_,cx,cy,dx,dy]) s (bv result) s ∧
      (result = true ↔ Geometry.Separated (gridPoint ax ay) (gridPoint bx by_)
        (gridPoint cx cy) (gridPoint dx dy)) := by
  refine ⟨_,steps_trans (exported_segmentsSeparated_unfold ax ay bx by_ cx cy dx dy s) ?_,
    segmentsSeparated_spec ax ay bx by_ cx cy dx dy⟩
  exact segmentsSeparated.code_correct_with_args [ax,ay,bx,by_,cx,cy,dx,dy]
    segmentsSeparated_valid (literal_pack [ax,ay,bx,by_,cx,cy,dx,dy] s)

theorem exported_segmentsSeparated_sound (ax ay bx by_ cx cy dx dy : Int) (s : State)
    (run : Evaluates (exportedCall "segmentsSeparated" 8 segmentsSeparated
      [ax,ay,bx,by_,cx,cy,dx,dy]) s (bv true) s) :
    ¬ ∃ p, Geometry.OnSegment (gridPoint ax ay) (gridPoint bx by_) p ∧
      Geometry.OnSegment (gridPoint cx cy) (gridPoint dx dy) p := by
  obtain ⟨result, hr, hs⟩ := exported_segmentsSeparated_correct ax ay bx by_ cx cy dx dy s
  have heq : result = true := by
    have := evaluates_unique hr run
    simpa [bv] using this.1
  exact Geometry.separated_sound (hs.mp heq)

theorem exported_raysSafe_unfold (ox oy ax ay bx by_ : Int) (s : State) :
    Steps (exportedCall "raysSafe" 6 raysSafe [ox,oy,ax,ay,bx,by_]) s
      (raysSafe.code (.struct [] ([ox,oy,ax,ay,bx,by_].map (fun x => Expr.val (iv x))))) s := by
  apply Steps.cons (by rfl)
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  apply steps_trans (unpack_step _ _ _ _ _ (by rfl))
  exact .refl

theorem exported_raysSafe_correct (ox oy ax ay bx by_ : Int) (s : State) :
    ∃ result : Bool,
      Evaluates (exportedCall "raysSafe" 6 raysSafe [ox,oy,ax,ay,bx,by_]) s (bv result) s ∧
      (result = true ↔ Geometry.orient (gridPoint ox oy) (gridPoint ax ay) (gridPoint bx by_) ≠ 0 ∨
        Geometry.dot (gridPoint ox oy) (gridPoint ax ay) (gridPoint bx by_) < 0) := by
  refine ⟨_,steps_trans (exported_raysSafe_unfold ox oy ax ay bx by_ s) ?_,
    raysSafe_spec ox oy ax ay bx by_⟩
  exact raysSafe.code_correct_with_args [ox,oy,ax,ay,bx,by_] raysSafe_valid
    (literal_pack [ox,oy,ax,ay,bx,by_] s)

end Sprouts.Cjr
