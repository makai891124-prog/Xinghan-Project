import ThirteenContinueBoth
import ThirteenPassageRim

/-! 只要反向有一份起点，正向两端就不可能都逐点覆盖。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}
variable {I J H L : Type}
variable {φ : I → Bits G v x l c} {ψ : J → Bits G v x l c}
variable {χ : H → Bits G v x l c'} {ζ : L → Bits G v x l c'}

variable [Nonempty I] [Nonempty J] [Nonempty H] [Nonempty L]

theorem Passage.flat_index {i j k : Passage} (h : i.triangle j k) :
    i.index j + j.index k + k.index i = 0 := by
  have left {i j k : Passage} (g : i.triangle j k) (m : i.mark j) :
      i.index j + j.index k + k.index i = 0 := by
    obtain ⟨t,both,n,l,r⟩ := Passage.advance g m
    rcases t with u|u
    · have v : ¬k.mark j := fun v => both ⟨u,v⟩
      simp [index,unitOf,m,n,l,r,u,v]
    · have v : ¬i.mark k := fun v => both ⟨v,u⟩
      simp [index,unitOf,m,n,l,r,u,v]
  have one {i j k : Passage} (g : i.triangle j k)
      (m : i.mark j ∨ j.mark k ∨ k.mark i) :
      i.index j + j.index k + k.index i = 0 := by
    rcases m with t|t|t
    · exact left g t
    · have := left (Passage.rot g) t
      omega
    · have := left (Passage.rot (Passage.rot g)) t
      omega
  by_cases pos : i.mark j ∨ j.mark k ∨ k.mark i
  · exact one h pos
  by_cases neg : j.mark i ∨ i.mark k ∨ k.mark j
  · have := one (Passage.symm h) neg
    have := reverse_index i j
    have := reverse_index j k
    have := reverse_index k i
    omega
  simp only [not_or] at pos neg
  simp [index,unitOf,pos.1,pos.2.1,pos.2.2,neg.1,neg.2.1,neg.2.2]


theorem Panel.no_domination (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (h : P.fourColumns Q φ ψ χ ζ) :
    ¬ P.dominates Q φ ψ χ ζ := by
  intro hi
  have total := rim (P.amount Q φ ψ χ ζ) (fun _ _ => Passage.reverse_index _ _) (by
    intro a b d ab bd da
    exact Passage.flat_index (P.pass_triangle Q h hi ab bd da))
  rw [P.amount_rim Q h] at total
  omega

theorem Panel.no_full_arrow (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (back : 0 < (Q.traffic P).length)
    (s : P.representedBy (P.traffic Q)) (t : Q.representedBy (P.arrivals Q)) :
    False := by
  have r : P.can (x Seat.p) A := ⟨fun _ => false,
    (Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper (fun _ => false)).2.1).read Seat.p⟩
  obtain ⟨d,m,_⟩ := (s _ _).mp r
  letI : Nonempty (P.departure Q) := ⟨⟨d,m⟩⟩
  letI := Q.departure_nonempty P back
  exact P.no_domination Q rim (P.arrows Q s t) (P.full_comparison Q _ _)

theorem Panel.one_way (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (hi : P.tilt Q) : Q.traffic P = [] := by
  obtain ⟨s,t⟩ := P.tilt_reads Q hi
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos fun pos =>
    P.no_full_arrow Q rim pos s t)

theorem Panel.pair_cap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (back : 0 < (Q.traffic P).length) :
    2*(P.traffic Q).length ≤ max P.space.length Q.space.length := by
  have h : ¬ P.tilt Q := by
    intro z
    rw [P.one_way Q rim z] at back
    exact (Nat.lt_irrefl 0 back)
  unfold tilt at h
  omega

end Xinghan.Joint
