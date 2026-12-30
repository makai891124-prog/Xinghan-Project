import ParityTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

variable {B C : (V → Fin 2) → Fin 2} {g : V → Fin 2} {J : Finset (V × V)}

def liftTwo (i : Fin 2) : ℤ := if i = 0 then 0 else 2

lemma lift_switch : ∀ u v : Fin 2, v ≠ 0 → liftTwo u + liftTwo (u + v) = 2 := by
  decide

variable [Fintype V]

theorem equal_signal (h : linearBit B) (H : Finset (V × V)) :
    (∑ f ∈ equalRows H, liftTwo (B (readFirst f))) =
      if visibleBit H B then (4 : ℤ) ^ Nat.card (Sector H) else 0 := by
  split
  next p =>
    obtain ⟨g,k,b⟩ := p
    let s := shiftFirst (fun j => g j ≠ 0)
    have maps (f : V → Hue) (m : f ∈ equalRows H) : s f ∈ equalRows H :=
      flat_shift (equal_flat H) (shift_blocks k) m
    let count := fun f : V → Hue => liftTwo (B (readFirst f))
    have e : (∑ f ∈ equalRows H, count f) = ∑ f ∈ equalRows H, count (s f) := by
      symm
      exact Finset.sum_nbij' s s maps maps (fun _ _ => shift_twice _ _)
        (fun _ _ => shift_twice _ _) (fun _ _ => rfl)
    have q : (∑ f ∈ equalRows H, (count f + count (s f))) = ∑ _ ∈ equalRows H, (2 : ℤ) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [show count (s f) = liftTwo (B (readFirst f) + B g) from
        congrArg liftTwo (shift_test h f g)]
      exact lift_switch _ _ b
    rw [Finset.sum_add_distrib,←e,Finset.sum_const,nsmul_eq_mul,sector_size,
      Nat.cast_pow,Nat.cast_ofNat] at q
    change (∑ f ∈ equalRows H, count f) = _
    omega
  next p =>
    apply Finset.sum_eq_zero
    intro f m
    exact ite_eq_left (not_not.mp fun t => p ⟨_,blocks_of_row m,t⟩)

def testSum (E J : Finset (V × V)) (B : (V → Fin 2) → Fin 2) : ℤ :=
  ∑ H ∈ E.powerset, (-1 : ℤ) ^ H.card *
    if visibleBit (H ∪ J) B then (4 : ℤ) ^ Nat.card (Sector (H ∪ J)) else 0

lemma union_rows (H J : Finset (V × V)) :
    (equalRows H).filter (joined J) = equalRows (H ∪ J) := by
  ext f
  simp only [equalRows,Finset.mem_filter,Finset.mem_univ,true_and,joined,
    Finset.forall_mem_union]

def withEqualities (E J : Finset (V × V)) :=
  (validRows E).filter (joined J)

theorem test_formula (h : linearBit B) (E J : Finset (V × V)) :
    testSum E J B = ∑ f ∈ withEqualities E J, liftTwo (B (readFirst f)) := by
  rw [withEqualities,Finset.sum_filter,weighted_inclusion,testSum]
  apply Finset.sum_congr rfl
  intro H _
  rw [←Finset.sum_filter,union_rows,equal_signal h]

end Xinghan.Plane
