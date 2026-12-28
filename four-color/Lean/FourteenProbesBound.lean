import FourteenProbesCharacter

/-! 只保留整张核都读成正号的边集。所有这样的筛后带符号系数，绝对值都不超过原来的总量。 -/

namespace Xinghan.Joint.Probes

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}


noncomputable def weighted (s : List V) (E : List (Edge V)) (F : (V → Bool) → Int) :=
  acc (switchCube s) (fun p => F p * slice E p)

noncomputable def coefficient (s : List V) (E : List (Edge V)) (χ : (V → Bool) → Int) :=
  acc (parts E) (fun D => (-1 : Int) ^ D.length * mark (closed D) *
    (size s D * mark (silent s D χ)))

theorem exact (nd : s.Nodup) (h : character χ) (E : List (Edge V)) :
    coefficient s E χ = weighted s E χ := by
  have r (p : V → Bool) : χ p * slice E p = acc (parts E)
      (fun D => (-1 : Int) ^ D.length * mark (closed D) * (χ p * mark (kernel D p))) := by
    rw [slice,← SignedSum.factor]
    apply SignedSum.change
    intro D _
    unfold term
    ac_rfl
  unfold weighted
  simp only [r]
  rw [exchange]
  simp only [SignedSum.factor,eliminate nd h,coefficient]

theorem block (h : ∀ x ∈ xs, 0 ≤ f x) (k : ∀ x, g x = 1 ∨ g x = -1) :
    -acc xs f ≤ acc xs (fun x => g x * f x) ∧
      acc xs (fun x => g x * f x) ≤ acc xs f := by
  induction xs with
  | nil => simp [acc]
  | cons x l ih =>
    obtain ⟨a,b⟩ := ih fun y m => h y (List.mem_cons_of_mem _ m)
    have c := h x List.mem_cons_self
    simp only [acc,List.map_cons,List.sum_cons] at a b ⊢
    rcases k x with w|w <;> rw [w] <;> omega

theorem bound (a : inside s E) (nd : s.Nodup) (h : character χ) :
    -Z s E ≤ coefficient s E χ ∧ coefficient s E χ ≤ Z s E := by
  rw [exact nd h,group]
  exact block (fun p _ => nonnegative a nd p) h.sign

theorem one : character (fun _ : V → Bool => 1) :=
  ⟨fun _ => .inl rfl,fun _ _ => rfl⟩

theorem full (nd : s.Nodup) (E : List (Edge V)) : coefficient s E (fun _ => 1) = Z s E := by
  rw [exact nd one,group]
  simp [weighted]

theorem probe (a : inside s E) (nd : s.Nodup) :
    (∃ χ, character χ ∧ coefficient s E χ ≠ 0) ↔ ∃ p q, proper E p q := by
  rw [← four_iff a nd]
  constructor
  · rintro ⟨χ,h,w⟩
    have := bound a nd h
    omega
  · intro h
    exact ⟨_,one,by rw [full nd]; omega⟩

end Xinghan.Joint.Probes
