import ThirteenSlice

/-! 一个二值分量决定事件时，未归一化的容斥响应只剩两个非零频率。 -/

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


open Xinghan.SignCube (character indicator sigma walsh total)
variable {I : Type}

noncomputable def oneBit (i : I) : I → Bool := fun j => decide (j = i)

theorem oneBit_ne (i : I) : oneBit i ≠ (fun _ => false) := by
  intro eq
  have := congrFun eq i
  simp [oneBit] at this

theorem oneBit_read {L : List I} {i : I} (nd : L.Nodup) (m : i ∈ L) (x : I → Bool) :
    character L (oneBit i) x = sigma true (x i) := by
  induction L with
  | nil => contradiction
  | cons k L ih =>
    obtain ⟨fresh,n⟩ := List.nodup_cons.mp nd
    change sigma (oneBit i k) (x k) * character L (oneBit i) x = _
    rcases List.mem_cons.mp m with rfl|r
    · have h : character L (oneBit i) x = character L (fun _ => false) x := by
        unfold character
        apply congrArg List.prod
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ i := fun e => fresh (e ▸ hj)
        simp [oneBit,ne]
      rw [h,SignCube.character_zero,Int.mul_one]
      simp [oneBit]
    · have ne : k ≠ i := fun e => fresh (e.symm ▸ r)
      rw [ih n r]
      simp [oneBit,ne,sigma]

theorem spectrum_slice {L : List I} (nd : L.Nodup) (all : ∀ i, i ∈ L) (i : I) (b : Bool)
    (F : (I → Bool) → Prop) (slice : ∀ x, F x ↔ x i = b) (t : I → Bool) :
    2 * walsh L (indicator F) t =
      (if t = (fun _ => false) then (2 : Int)^L.length else 0) +
      sigma true b * (if t = oneBit i then (2 : Int)^L.length else 0) := by
  let A (r : I → Bool) (x : I → Bool) := character L r x * character L t x
  have orth (r) : total L (A r) = if t = r then (2 : Int)^L.length else 0 := by
    have eq : (∀ j ∈ L, r j = t j) ↔ t = r :=
      ⟨fun h => funext fun j => (h j (all _)).symm,fun h j _ => congrFun h.symm j⟩
    simp only [A,SignCube.orthogonal L nd,eq]
  have point (x : I → Bool) :
      2 * (indicator F x * character L t x) =
      A (fun _ => false) x + sigma true b * A (oneBit i) x := by
    simp only [A,oneBit_read nd (all i),SignCube.character_zero,indicator,slice]
    cases b <;> cases z : x i <;> simp [sigma] <;> omega
  rw [← orth (fun _ => false),← orth (oneBit i)]
  unfold walsh total
  rw [← SignCube.sum_scale,← SignCube.sum_scale,← SignCube.sum_add]
  exact congrArg List.sum (List.map_congr_left (fun x _ => point x))

theorem Panel.two_modes (P : Panel G v x l f c) {β : Bool}
    (slice : ∀ σ, ¬Stuck5 G v x f (P.start σ) ↔ σ i = β) (t : Bits G v x l c) :
    2 * P.spectrum t =
      (if t = (fun _ => false) then (P.space.length : Int) else 0) +
      sigma true β * (if t = oneBit i then (P.space.length : Int) else 0) := by
  have nd : P.coordinates.Nodup := ids_nd _ _ _
  have all : ∀ i, i ∈ P.coordinates := ids_all _ _ _
  have size : (P.space.length : Int) = (2 : Int) ^ P.coordinates.length := by
    simp [space,block_length,coordinates]
  unfold spectrum
  rw [SignCube.response_eq nd all,size]
  exact spectrum_slice nd all i β _ (fun σ => (Twin.avoids_trace P.finite σ).trans (slice σ)) t

end Xinghan.Joint
