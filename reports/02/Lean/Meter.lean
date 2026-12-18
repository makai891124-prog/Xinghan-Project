import Color
import Cuts

/-! Operational bridge. Each cut is a separate task. Its decoder must
distinguish every tuple of independent labels active there. Each label
has a dyadic alphabet, indexed by its bit length. No assumption of
local linear maps or existence of a single simultaneous network. -/
namespace Meter
variable {X : Type}

structure Label (X : Type) where
  bits : Nat
  root : X
  rest : List X

def load (q : X → Bool) : List (Label X) → Nat
  | [] => 0
  | l::ls => (if Cuts.active q l.root l.rest then l.bits else 0) + load q ls

def fee (cs : Cuts.System X) : List (Label X) → Nat
  | [] => 0
  | l::ls => Cuts.cost cs l.root l.rest * l.bits + fee cs ls

def Possible (labels : List (Label X)) : Cuts.System X → Nat → Prop
  | [], _ => True
  | (q,w)::cs, b => ∃ k r, Color.Observes (Color.complete (2 ^ load q labels)) k ∧
                     Possible labels cs r ∧ w*k + r ≤ b

theorem bits_iff (d k : Nat) :
    Color.Observes (Color.complete (2^d)) k ↔ d ≤ k := by
  rw [Color.clique_binary]
  constructor
  · exact fun h => Nat.le_of_not_gt fun lt =>
      Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide) lt) h
  · exact Nat.pow_le_pow_right (by decide)

theorem exchange (q : X → Bool) (w : Nat) (cs : Cuts.System X) (ls : List (Label X)) :
    fee ((q,w)::cs) ls = w * load q ls + fee cs ls := by
  induction ls with
  | nil => simp [fee,load]
  | cons l ls ih =>
    rw [fee,ih,load,fee,Cuts.cost,Nat.add_mul,Nat.mul_add]
    have h : Cuts.charge q w l.root l.rest * l.bits =
        w * (if Cuts.active q l.root l.rest then l.bits else 0) := by
      cases ha : Cuts.active q l.root l.rest <;> simp [Cuts.charge,ha]
    rw [h]; omega

/-- Exact minimum: dyadic labels, arbitrary binary questions, independent tasks. -/
theorem optimum (ls : List (Label X)) (cs : Cuts.System X) (b : Nat) :
    Possible ls cs b ↔ fee cs ls ≤ b := by
  induction cs generalizing b with
  | nil =>
    have hz : fee [] ls = 0 := by
      induction ls with
      | nil => rfl
      | cons l ls ih => simp [fee,Cuts.cost,ih]
    simp [Possible,hz]
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    rw [Possible, exchange]
    constructor
    · rintro ⟨k,r,hk,hr,hb⟩
      exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left w
        ((bits_iff _ _).mp hk)) ((ih r).mp hr)) hb
    · intro h
      exact ⟨load q ls,fee cs ls,(bits_iff _ _).mpr (Nat.le_refl _),
        (ih _).mpr (Nat.le_refl _),h⟩

theorem price_for_one (cs : Cuts.System X) (x : X) (ys : List X) (d b : Nat) :
    Possible [⟨d,x,ys⟩] cs b ↔ Cuts.cost cs x ys * d ≤ b := by
  simp [optimum, fee]

/-- With the same six pair prices there are systems in which six ticks do
    and do not suffice for one shared bit. -/
theorem operational_gap :
    let s := Cuts.rectangle 1 1
    let t := Cuts.rectangle 1 0
    let ls : List (Label Cuts.Corner) := [⟨1,.A,[.B,.C,.D]⟩]
    (∀ x y, Cuts.dist s x y = Cuts.dist t x y) ∧
    (¬ Possible ls s 6) ∧ Possible ls t 6 := by
  exact ⟨Cuts.equal_pairs_different_cost.1, fun h =>
    (by decide : ¬ Cuts.cost (Cuts.rectangle 1 1) .A [.B,.C,.D] * 1 ≤ 6)
      ((price_for_one _ _ _ _ _).mp h),
    (price_for_one _ _ _ _ _).mpr (by decide)⟩

end Meter
