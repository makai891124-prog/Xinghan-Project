import Frames

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} {G : Hypermap D} {z : D → Digit} {s : D × Digit → Color}


/-- The action of a unit of order three on the additive Klein group. -/
def rotate : Color → Color
  | Color0 => Color0
  | Color1 => Color2
  | Color2 => Color3
  | Color3 => Color1

lemma rotation_code : ∀ t : Digit, rotate (code t) = code (t+1) := by decide
lemma rotation_add : ∀ a b, rotate (addc a b) = addc (rotate a) (rotate b) := by decide
lemma rotation_fix : ∀ a, addc a (rotate a) = rotate (rotate a) := by decide
lemma rotation_cycle : ∀ a, rotate (rotate (rotate a)) = a := by decide
lemma duplicate_cancels (a b c : Color) : addc (addc a b) (addc a c) = addc b c := by
  rw [addcC a b,← addcA,addKc]

def shift (x : D × Digit) := (x.1,x.2 + 1)

def discrepancy (s : D × Digit → Color) (x : D × Digit) :=
  addc (s (shift x)) (rotate (s x))

theorem Frame.edge_const (hs : Frame G z s) (x : D × Digit) :
    discrepancy s ((threefold G z).edge x) = discrepancy s x := by
  rcases x with ⟨x,t⟩
  change addc (s (G.edge x,t+1)) (rotate (s (G.edge x,t))) =
    addc (s (x,t+1)) (rotate (s (x,t)))
  rw [hs.edge,hs.edge,rotation_add,rotation_code,duplicate_cancels]

theorem Frame.face_const (hs : Frame G z s) (x : D × Digit) :
    discrepancy s ((threefold G z).face x) = discrepancy s x := by
  rcases x with ⟨x,t⟩
  change addc (s (G.face x,t - z (G.face x) + 1)) (rotate (s (G.face x,t - z (G.face x)))) =
    addc (s (x,t+1)) (rotate (s (x,t)))
  rw [sub_add_eq_add_sub,hs.face,hs.face]

variable [Fintype D]

theorem Frame.node_const (hs : Frame G z s) (x : D × Digit) :
    discrepancy s ((threefold G z).node x) = discrepancy s x := by
  have hh := hs.face_const ((threefold G z).edge ((threefold G z).node x))
  rw [(threefold G z).nodeK,hs.edge_const] at hh
  exact hh.symm

theorem Frame.global (hs : Frame G z s) (hc : (threefold G z).Connected)
    (x y : D × Digit) : discrepancy s x = discrepancy s y := by
  have h := connect_of_nComp_eq_one (threefold G z).glinkC hc (Set.mem_univ x) (Set.mem_univ y)
  induction h with
  | refl => rfl
  | tail _ e ih =>
    rw [ih]
    rcases e with rfl|rfl|rfl
    · exact (hs.edge_const _).symm
    · exact (hs.node_const _).symm
    · exact (hs.face_const _).symm

/-- All charged faces have *the very same* colour, even with disjoint stars. -/
theorem Frame.agree (hs : Frame G z s) (hc : (threefold G z).Connected)
    (x y : D) (hx : charge G.face z x ≠ 0) (hy : charge G.face z y ≠ 0)
    (a b : Digit) : s (x,a) = s (y,b) := by
  have h := hs.global hc (x,a) (y,b)
  change addc (s (x,a+1)) (rotate (s (x,a))) = addc (s (y,b+1)) (rotate (s (y,b))) at h
  rw [hs.fixed hx (a+1) a,hs.fixed hy (b+1) b,rotation_fix,rotation_fix] at h
  simpa only [rotation_cycle] using congrArg rotate h

/-- Put a charged face at the origin. Then the change of sheet rotates all
    three nonzero symbols, with no residual translation. -/
theorem Frame.center (hs : Frame G z s) (hc : (threefold G z).Connected)
    (x : D) (hx : charge G.face z x ≠ 0) :
    ∃ w, Frame G z w ∧ (∀ u, w (shift u) = rotate (w u)) ∧
      (∀ y, charge G.face z y ≠ 0 → ∀ a, w (y,a) = Color0) := by
  let w := fun u => addc (s u) (s (x,0))
  have hw : Frame G z w := by
    constructor
    · intro y t
      unfold w
      rw [hs.edge,addcA]
    · intro y t
      unfold w
      rw [hs.face]
  have zero (y : D) (hy : charge G.face z y ≠ 0) (a : Digit) : w (y,a) = Color0 :=
    (addc_eq0 _ _).mpr (hs.agree hc y x hy hx a 0)
  refine ⟨w,hw,?_,zero⟩
  intro u
  apply (addc_eq0 _ _).mp
  have h := hw.global hc u (x,0)
  change discrepancy w u = addc (w (x,0+1)) (rotate (w (x,0))) at h
  rw [zero _ hx,zero _ hx] at h
  exact h

end Xinghan.Plane
