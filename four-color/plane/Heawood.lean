import TaitAtlas
import Mathlib.Algebra.Group.Fin.Basic

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} {G : Hypermap D}

abbrev Digit := Fin 3


/-- Around a face visit the *destination* of each step. This convention
    ensures that the following node update cancels the last face update. -/
def total (f : D → D) (z : D → Digit) (x : D) : ℕ → Digit
  | 0 => 0
  | k+1 => total f z x k + z (f^[k+1] x)

def retreat (f : D → D) (z : D → Digit) (x : D) (a : Digit) : Digit := a - z (f x)

lemma walk_value (f : D → D) (z : D → Digit) (x : D) (a : Digit) (k : ℕ) :
    (stepMap f (retreat f z))^[k] (x,a) = (f^[k] x,a - total f z x k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [iterate_succ_apply',ih,total,iterate_succ_apply']
    simp [stepMap,retreat,sub_add_eq_sub_sub]

lemma zero_lap [Finite D] {f : D → D} (hf : Injective f) (z : D → Digit) :
    Returns f (retreat f z) ↔ ∀ x, total f z x (order f x) = 0 := by
  constructor
  · intro h x
    have hp := fconnect_iterate (stepMap f (retreat f z)) (x,(0 : Digit)) (order f x)
    rw [walk_value,iter_order hf] at hp
    have hx := h x _ _ hp
    simpa using hx.symm
  · intro h x a b p
    obtain ⟨m,hm⟩ := fconnect_iff_iterate.mp p
    have hb : IsPeriodicPt f m x := by
      rw [walk_value] at hm
      exact congrArg Prod.fst hm
    let F := stepMap f (retreat f z)
    have h1 : IsPeriodicPt F (order f x) (x,a) := by
      change F^[order f x] (x,a) = (x,a)
      unfold F
      rw [walk_value,iter_order hf,h,sub_zero]
    have hdiv : order f x ∣ m := by
      rw [order_eq_minimalPeriod hf]
      exact hb.minimalPeriod_dvd
    have he : F^[m] (x,a) = (x,a) :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans h1.minimalPeriod_dvd hdiv)
    exact congrArg Prod.snd (he.symm.trans hm)

def code : Digit → Color
  | 0 => Color1
  | 1 => Color2
  | 2 => Color3

def index : Color → Digit
  | Color0 => 0
  | Color1 => 0
  | Color2 => 1
  | Color3 => 2

lemma decode_nonzero (a : Color) (h : a ≠ Color0) : code (index a) = a := by
  cases a
  · exact False.elim (h rfl)
  all_goals rfl

lemma code_ne : ∀ i, code i ≠ Color0 := by decide

/-- Two elementary identities of the palette. No graph occurs here. -/
lemma code_step : ∀ a s : Digit, s ≠ 0 →
    addc (code (a+s+s)) (code (a+s)) = code a := by decide

lemma triple_cycle : ∀ a b c : Digit, a ≠ b → b ≠ c → c ≠ a →
    c-b = b-a := by decide

lemma triple_update : ∀ a s : Digit, a+s+s+s = a := by decide

structure Signs (G : Hypermap D) (z : D → Digit) : Prop where
  live : ∀ x, z x ≠ 0
  same : ∀ x, z (G.node x) = z x
  zero : ∀ x, total G.face z x (order G.face x) = 0

def turn (G : Hypermap D) (z : D → Digit) : Moves G Digit where
  e _ t := t
  n x t := t + z x
  f := retreat G.face z
  triangle x t := by simp [retreat]

variable [Fintype D]

lemma turn_flat (h : G.Cubic) {z : D → Digit} (s : Signs G z) :
    (turn G z).Flat := by
  constructor
  · exact stay _
  · apply return_three (fun x => G.cubicP.mp h x (Set.mem_univ x))
    intro x t
    change t + z x + z (G.node x) + z (G.node (G.node x)) = t
    rw [s.same, s.same, s.same, triple_update]
  · exact (zero_lap G.faceI z).mpr s.zero

theorem signs_tait (hp : G.Planar) (h : G.Cubic) {z : D → Digit} (s : Signs G z) :
    ∃ a, Tait G a := by
  obtain ⟨a,ha⟩ := (turn G z).integrate hp (turn_flat h s)
  have he (x : D) : a (G.edge x) = a x := ha.edge x
  have hn (x : D) : a (G.node x) = a x + z x := ha.node x
  refine ⟨code ∘ a,?_,fun _ => code_ne _,?_⟩
  · intro x
    simp only [comp_apply,he]
  · intro x
    simp only [comp_apply,hn,s.same]
    exact code_step _ _ (s.live x)

end Xinghan.Plane
