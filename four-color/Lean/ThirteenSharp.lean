import ThirteenTwoModes

/-!
# 总出口数恰为四分之一时，两端各由一个自由分量控制

这是一条必要条件，没有预设能达到等号。两个分量各在自己的块中读取。
-/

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


open Xinghan.SignCube (sigma)

def Panel.single_signal (P : Panel G v x l f c) :=
  ∃ i β, (∀ σ, ¬Stuck5 G v x f (P.start σ) ↔ σ i = β) ∧
    P.spectrum (oneBit i) = sigma true β * P.zeroMode ∧ 0 < P.zeroMode ∧
    (∀ t, P.spectrum t ≠ 0 ↔ t = (fun _ => false) ∨ t = oneBit i)

theorem Panel.fixed_signal (P : Panel G v x l f c) {β : Bool}
    (slice : ∀ σ, ¬Stuck5 G v x f (P.start σ) ↔ σ i = β) :
    P.single_signal := by
  have ne := oneBit_ne i
  have nz := P.two_modes slice (fun _ => false)
  rw [ite_eq_left rfl,ite_eq_right (Ne.symm ne),Int.mul_zero,Int.add_zero] at nz
  have lo := P.space_pos
  have pos : 0 < P.zeroMode := by unfold zeroMode; omega
  have atI := P.two_modes slice (oneBit i)
  rw [ite_eq_right ne,ite_eq_left rfl,Int.zero_add,← nz] at atI
  have single : P.spectrum (oneBit i) = sigma true β * P.zeroMode := by
    unfold zeroMode
    rcases β <;> simp [sigma] at atI ⊢ <;> omega
  refine ⟨i,β,slice,single,pos,?_⟩
  intro t
  constructor
  · intro n
    apply byContradiction
    intro h
    obtain ⟨a,b⟩ := not_or.mp h
    have z := P.two_modes slice t
    simp only [ite_eq_right a,ite_eq_right b,Int.mul_zero,Int.add_zero] at z
    omega
  rintro (rfl|rfl)
  · exact Int.ne_of_gt pos
  rw [single]
  cases β <;> simp [sigma] <;> omega

/-- 左块恰好一半走到右块，右块所有行都走回左块。 -/
def Panel.half_stream (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.space.length = 2*P.early.length ∧ Q.early.length = 0 ∧
  P.space.length = 2*(P.traffic Q).length ∧ Q.space.length = (Q.traffic P).length ∧
  P.is_slice (P.traffic Q) ∧ Q.is_slice (P.arrivals Q) ∧ P.single_signal

theorem Panel.both_slices (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (eq : P.space.length = Q.space.length)
    (half : P.space.length = 2*P.early.length) (clear : Q.early.length = 0)
    (out' : P.space.length = 2*(P.traffic Q).length)
    (in' : Q.space.length = (Q.traffic P).length) : P.half_stream Q := by
  have pos := P.space_pos
  have big : Q.tilt P := by unfold tilt; omega
  obtain ⟨_,_,_,left,right⟩ := Q.reverse_cap P rim big (by omega)
  have sub := left out'
  refine ⟨half,clear,out',in',sub,right (by omega),?_⟩
  obtain ⟨j,β,read⟩ := sub
  have split := P.split_rows Q
  have n : P.elsewhere Q = [] := List.length_eq_zero_iff.mp (by omega)
  apply P.fixed_signal (i := j) (β := !β)
  intro σ
  have iff : Stuck5 G v x f (P.start σ) ↔ P.start σ ∈ P.traffic Q := by
    rw [P.traffic_spec Q]
    refine ⟨fun h => ⟨P.start_mem σ,h,?_⟩,fun t => t.2.1⟩
    apply byContradiction
    intro no
    have := (P.else_spec Q).mpr ⟨P.start_mem σ,h,no⟩
    rw [n] at this
    contradiction
  rw [iff,read]
  exact ⟨Bool.eq_not_of_ne,by intro z; simp [z]⟩

/-- 这里数两个块中全部能提前离开的行，不能只数某个选出的子集。 -/
theorem Panel.quarter_sharp (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c')
    (tight : 4*(P.early.length + Q.early.length) = P.space.length + Q.space.length) :
    P.space.length = Q.space.length ∧ (P.half_stream Q ∨ Q.half_stream P) := by
  have h := P.half_larger Q rim same diff cover
  have full := P.full_two Q same cover
  have a := P.flow_bound Q same diff full
  have b := Q.flow_bound P (fun _ m => (same _ m).symm) (Ne.symm diff) (P.full_rebase Q same full)
  rw [List.length_append] at a b
  have s := P.split_rows Q
  have t := Q.split_rows P
  have e : P.space.length = Q.space.length := by omega
  refine ⟨e,?_⟩
  rcases h with h|h
  · exact .inl (P.both_slices Q rim e (by omega) (by omega) (by omega) (by omega))
  exact .inr (Q.both_slices P rim e.symm (by omega) (by omega) (by omega) (by omega))

end Xinghan.Joint
