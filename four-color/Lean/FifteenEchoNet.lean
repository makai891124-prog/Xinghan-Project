import FifteenEchoPort

/-!
同一张网从核心的 8、4、0 三臂出发，沿每一层使用真实的公共边。在反向标定后，域元素到数对的映射仍对加法相容。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

open Edge
variable {n : Nat}

/-- Only the first entry differs from the previous chain. Map edge names
    on the newly attached side, not on the core vertices. -/
def rotate : Edge n → Edge n
  | central e => central (if e=4 then 8 else if e=0 then 4 else if e=8 then 0 else e)
  | next i h => next i h

def web (n : Nat) : List (Star (Edge n)) :=
    corePart n ++ ((List.finRange n).flatMap ring).map (onStar rotate)

def port : Q → Core
  | .exp .z => 8
  | .exp .a => 4
  | _ => 0

def put (b : Bool) (x : Q) : Pair :=
  if x=0 then (0,0) else here b (port x)

theorem additive (b : Bool) (x y : Q) :
    put b (x+y) = sumPair (put b x) (put b y) := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> cases b <;> decide

def vector (b : Bool) (w : Word n) (e : Edge n) := here b (old w e)

theorem read_vector (b : Bool) (w : Word n) (e f : Edge n) :
    measure b w e f = j (vector b w e) (vector b w f) := rfl

theorem transfer_layer (b : Bool) (w : Word n) (i : Fin n) {e : Edge n}
    (h : Belongs i e) : vector b w (rotate e) = put b (cast w e).1 := by
  cases h with
  | input p =>
    rw [entry_value]
    unfold entryAt
    split
    · cases b <;> cases p <;> rfl
    simp only [rotate,vector,old]
    generalize w _ = x
    cases b <;> cases p <;> cases x <;> rfl
  | localEdge k =>
    have y : ∀ (a x : Bool) (t : Slot),
        here a (returnTo x t)=put a (output x t) := by decide
    exact y _ _ _

theorem same_ring {i : Fin n} {s} (g : s ∈ ring i) :
    Belongs i s.1 ∧ Belongs i s.2.1 ∧ Belongs i s.2.2 := by
  have a {s} (m : s ∈ ([(entryAt i .a,next i 2,next i 5),(next i 5,next i 4,next i 8),
      (next i 8,next i 7,next i 10),(next i 10,next i 0,entryAt i .z),
      (next i 3,entryAt i .b,next i 1),(next i 9,next i 4,next i 6),
      (next i 11,next i 7,next i 9),(next i 1,next i 0,next i 11)] : List (Star (Edge n)))) :
      Belongs i s.1 ∧ Belongs i s.2.1 ∧ Belongs i s.2.2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_,?_,?_⟩ <;> simp only <;> first | apply Belongs.input | apply Belongs.localEdge
  unfold ring at g
  rcases List.mem_append.mp g with u|u
  · exact a u
  split at u
  · obtain rfl := List.mem_singleton.mp u
    exact ⟨.localEdge _,.localEdge _,.localEdge _⟩
  contradiction

theorem core_match {s} (h : s∈corePart n) (b : Bool) (w : Word n) :
    balanced (onStar (vector b w) s) := by
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  change (here b v.2.2)=sumPair (here b v.1) (here b v.2.1)
  have z : ∀ a : Bool, ∀ t ∈ base23, (here a t.2.2)=sumPair (here a t.1) (here a t.2.1) := by decide
  rcases List.mem_append.mp m with m|m
  · exact z _ _ m
  split at m
  · obtain rfl := List.mem_singleton.mp m
    cases b <;> rfl
  contradiction

theorem simultaneous (b : Bool) (w : Word n) {s} (m : s ∈ web n) :
    balanced (onStar (vector b w) s) := by
  rcases List.mem_append.mp m with g|g
  · exact core_match g b w
  obtain ⟨t,l,rfl⟩ := List.mem_map.mp g
  obtain ⟨i,_,p⟩ := List.mem_flatMap.mp l
  obtain ⟨x,y,z⟩ := same_ring p
  have a := inner_balance w i p
  simp only [balanced,onStar] at a ⊢
  rw [transfer_layer b w i x,transfer_layer b w i y,transfer_layer b w i z,a]
  exact additive _ _ _

theorem compatible (b : Bool) (w : Word n) : parity (measure b w) (web n) := by
  intro t g a
  have h := simultaneous b w g
  simp only [balanced,onStar] at h
  simp only [read_vector,h,left_add]

def col (n : Nat) (b : Bool) (e : Core) := Edge.central (n:=n) (tilt b e)

theorem undo (b : Bool) (w : Word n) (e : Core) :
    vector b w (col n b e)=core e := by
  cases b <;> simp [col,vector,old,here,tilt,pole_twice]

def paint (b : Bool) (w : Word n) (v : Bool) :=
  ink3 (measure b w) (col n b (third v)) (col n b (second v)) (col n b 4)

theorem extract (b : Bool) (w : Word n) (v : Bool) (e : Edge n) :
    project3 (measure b w) (col n b (third v)) (col n b (second v)) (col n b 4) e =
      side v (vector b w e) := by
  simp only [project3,read_vector,undo,formula]

theorem active_here (b : Bool) (w : Word n) (v : Bool) (e : Edge n) :
    side v (vector b w e)≠0 := by
  have h := cast_live w (central (tilt b (old w e)))
  cases v
  · exact h.1
  exact h.2

theorem paint_ok (b : Bool) (w : Word n) (v : Bool) : Proper (web n) (paint b w v) := by
  apply read3 (compatible b w)
  intro e
  apply (uneven_iff _ _ _).mpr
  change project3 (measure b w) _ _ _ e ≠ 0
  rw [extract]
  exact active_here _ _ _ _

theorem faithful (b : Bool) (w : Word n) (v : Bool) (i : Fin n) :
    paint b w v (tap i) = paint b w v (central 8) ↔ w i=true := by
  have u (a y d : Bool) : phase (side d (here a (selectArm 4 8 y))) =
      phase (side d (here a 8)) ↔ y=true := by
    cases a <;> cases y <;> cases d <;> decide
  simp only [paint,ink3,extract,vector]
  rw [lift];exact u _ _ _

end Xinghan.Marked.Contact.Span.Echo
