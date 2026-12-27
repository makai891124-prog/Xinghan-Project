import ThirteenStarForced

/-! 离开占半数的大块，旧 B、旧 C 必各有一个点改变第一坐标。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {S : List (V → Color)}


def Panel.bothLost (P : Panel G v x l f c) :=
  ∀ σ (d : V → Color), P.legal d → mask d ≠ mask c →
    ∃ b e, P.start σ b = f B ∧ P.start σ e = f C ∧
      mask d b ≠ mask c b ∧ mask d e ≠ mask c e

theorem Panel.old_two (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (m : d₁ ∈ P.space) (σ : Bits G v x l c) :
    ∃ b e, d₁ b = f B ∧ d₁ e = f C ∧
      mask (P.half σ) b ≠ mask c b ∧ mask (P.half σ) e ≠ mask c e := by
  obtain ⟨d,old⟩ := P.space_spec.mp m
  have ch := Twin.chart_of_same P.chart d.2
  have h := (P.space_spec.mp (P.start_mem σ)).1
  have start := Twin.chart_of_same P.chart h.2
  have jam := P.stuck bad h.1 h.2
  obtain ⟨i,e,bi⟩ := Twin.old_b_neighbor h.1 start jam
  obtain ⟨k,z,ck⟩ := Twin.old_c_neighbor h.1 start jam
  have lostB := Twin.loses_neighbor P.wheel P.finite h.1 start P.pair jam e bi
  have lostC := Twin.loses_q_neighbor P.wheel P.finite h.1 start P.pair jam z ck
  have neq : f B ≠ f C := fun eq => nomatch P.chart.separate eq
  have stayB : d₁ i = f B := by
    have b' : mask d₁ i = (f B).1 :=
      (congrFun old i).trans (show (P.start σ i).1 = (f B).1 from congrArg Prod.fst bi)
    exact (Fixed.two_in_one_bit _ _ _ neq P.pair b').resolve_right (fun q =>
      d.1 _ _ e ((show d₁ (x s) = f C from ch.read s).trans q.symm))
  have stayC : d₁ k = f C :=
    (Twin.q_mask_c d.1 ch P.pair z).mpr
      ((congrFun old k).trans ((congrArg Prod.fst ck).trans P.pair.symm))
  have maskOld := (P.space_spec.mp (P.start_mem σ)).2
  rw [← maskOld]
  exact ⟨i,k,stayB,stayC,lostB,lostC⟩

theorem Panel.both_lost (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x)
    (full : Full (cut G v).edge (lanePin x l) c S)
    (big : 2 * P.space.length = S.length) : P.bothLost := by
  intro τ d hd ne
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  have bit : mask d u ≠ mask c u := by
    intro he
    have m := (P.from_space P (fun _ _ => rfl) u).exhaust bad ep eq full
      (Nat.le_of_eq big.symm) hd he
    exact ne (P.space_spec.mp m).2
  obtain ⟨σ,rfl⟩ := (P.cell_other bad ep eq full big hd bit).1
  exact P.old_two bad (P.start_mem τ) σ

theorem Trio.both_lost (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) (k : P.tenFork Q R) : P.bothLost := by
  apply P.both_lost bad rim h.full
  simp only [List.length_append]
  have a := k.1.1
  have b := k.1.2.1
  omega

end Xinghan.Joint
