import ThirteenQuarter

/-!
# 用原有的带符号容斥式读这些出口

零频项就是在前五次检测中找到出口的实际行数。对选出的较大块，
零频项的平方至少占全部平方和的一半。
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

open Xinghan.SignCube (response indicator walsh total)

noncomputable def Panel.coordinates (_P : Panel G v x l f c) :=
  ids (laneSupport x l) (cut G v).edge c

noncomputable def Panel.spectrum (P : Panel G v x l f c) (t : Bits G v x l c) :=
  response P.coordinates t (Twin.traceTests G v x l f c)

noncomputable def Panel.zeroMode (P : Panel G v x l f c) :=
  P.spectrum (fun _ => false)

noncomputable def Panel.squareSum (P : Panel G v x l f c) :=
  total P.coordinates (fun t => P.spectrum t * P.spectrum t)

theorem Panel.exact_zero (P : Panel G v x l f c) : P.zeroMode = (P.early.length : Int) := by
  unfold zeroMode spectrum coordinates
  have he : P.early.length = Sieve.count P.space (fun d => ¬Stuck5 G v x f d) := by
    unfold early Sieve.count Sieve.restrictTo
    apply congrArg List.length
    apply List.filter_congr
    intro t _
    simp
  rw [he]
  rw [SignCube.response_count (ids_nd _ _ _) (ids_all _ _ _),space,block,BitFiber.count_map]
  apply congrArg (fun n : Nat => (n : Int))
  exact Sieve.count_congr fun _ _ => Twin.avoids_trace P.finite _

theorem Panel.exact_square (P : Panel G v x l f c) :
    P.squareSum = (P.space.length : Int) * P.zeroMode := by
  let T := Twin.traceTests G v x l f c
  let g := indicator (Clauses.Avoids T)
  have nd : P.coordinates.Nodup := ids_nd _ _ _
  have all : ∀ i, i ∈ P.coordinates := ids_all _ _ _
  have read (t) : P.spectrum t = walsh P.coordinates g t :=
    SignCube.response_eq nd all t T
  have idempotent : (fun i => g i * g i) = g := by
    funext i
    by_cases h : Clauses.Avoids T i <;> simp [g,indicator,h]
  have zero : walsh P.coordinates g (fun _ => false) = total P.coordinates g := by
    simp only [walsh,SignCube.character_zero,Int.mul_one]
  have size : (P.space.length : Int) = (2 : Int) ^ P.coordinates.length := by
    simp [space,block_length,coordinates]
  simp only [squareSum,zeroMode,read]
  rw [SignCube.parseval P.coordinates nd g,idempotent,zero,size]

theorem Panel.half_energy (P : Panel G v x l f c) (bound : P.space.length ≤ 2 * P.early.length) :
    0 < P.zeroMode ∧ (P.space.length : Int) ≤ 2 * P.zeroMode ∧
    P.squareSum ≤ 2 * (P.zeroMode * P.zeroMode) := by
  have pos := P.space_pos
  have lo : 0 < P.zeroMode := by rw [P.exact_zero]; omega
  have hi : (P.space.length : Int) ≤ 2 * P.zeroMode := by rw [P.exact_zero]; omega
  exact ⟨lo,hi,by rw [P.exact_square,← Int.mul_assoc]
                  exact Int.mul_le_mul_of_nonneg_right hi (by omega)⟩

theorem Setup.large_response (P : Setup G v x l f c)
    (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    ∃ (y : V → Color) (R : Panel G v x l f y),
      Same (lanePin x l) c y ∧ S.length ≤ 2*R.space.length ∧
      R.space.length ≤ 2*R.early.length ∧ S.length ≤ 4*R.early.length ∧
      (∀ d ∈ R.early, Twin.Witness G v x l f d) ∧
      0 < R.zeroMode ∧ (R.space.length : Int) ≤ 2 * R.zeroMode ∧
      R.squareSum ≤ 2 * (R.zeroMode * R.zeroMode) := by
  obtain ⟨y,R,same,m,n⟩ := P.select_large rim nd full
  exact ⟨y,R,same,m,n,by omega,fun _ => R.early_witness,R.half_energy n⟩

/-- 有向三角面版本直接给出一张无重复全表、一个代表与其容斥系数。 -/
theorem Setup.five_signal (P : Setup G v x l f c) {fs : List (Ten.Face V)}
    (surface : Flux.Surface (cut G v).edge x fs) :
    ∃ (S : List (V → Color)) (y : V → Color) (R : Panel G v x l f y),
      S.Nodup ∧ Full (cut G v).edge (lanePin x l) c S ∧
      Same (lanePin x l) c y ∧ S.length ≤ 2*R.space.length ∧
      R.space.length ≤ 2*R.early.length ∧ S.length ≤ 4*R.early.length ∧
      (∀ d ∈ R.early, Twin.Witness G v x l f d) ∧
      0 < R.zeroMode ∧ (R.space.length : Int) ≤ 2 * R.zeroMode ∧
      R.squareSum ≤ 2 * (R.zeroMode * R.zeroMode) := by
  obtain ⟨S,nd,full⟩ := P.some_full
  obtain ⟨y,R,h⟩ := P.large_response (surface_rim surface) nd full
  exact ⟨S,y,R,nd,full,h⟩

end Xinghan.Joint
