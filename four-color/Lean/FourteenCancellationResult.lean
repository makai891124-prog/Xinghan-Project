import FourteenCancellationCharacter

/-! 能补全的簇中每一项都同号。不能补全时正负两类精确抵消，并有一个奇数见证。 -/

namespace Xinghan.Joint.Cancellation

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


def eligible (D : List (Edge V)) (p : V → Bool) := closed D ∧ kernel D p

def bad (E : List (Edge V)) (p : V → Bool) :=
  ∃ D, D.Sublist E ∧ eligible D p ∧ D.length % 2 = 1

noncomputable def amount (E : List (Edge V)) (p : V → Bool) (b : Nat) :=
  acc (parts E) (fun D => mark (eligible D p ∧ D.length % 2 = b))

theorem difference (E : List (Edge V)) (p : V → Bool) :
    slice E p = amount E p 0 - amount E p 1 := by
  have h (D : List (Edge V)) : term D p =
      mark (eligible D p ∧ D.length % 2 = 0) + (-1) * mark (eligible D p ∧ D.length % 2 = 1) := by
    unfold term eligible
    rw [← sign]
    by_cases a : closed D
    · by_cases b : kernel D p
      · by_cases r : D.length % 2 = 0
        · simp [mark,phase,a,b,r,show (D.length:Int) % 2 = 0 by omega]
        · simp [mark,phase,a,b,show D.length % 2 = 1 by omega,show (D.length:Int) % 2 ≠ 0 by omega]
      · simp [b,mark]
    · simp [a,mark]
  unfold slice amount acc
  simp only [h]
  rw [sum_add,sum_scale]
  omega

theorem present (E : List (Edge V)) (p : V → Bool) : 0 < amount E p 0 := by
  have ok : eligible ([] : List (Edge V)) p := ⟨fun _ => rfl,fun _ => rfl⟩
  exact (positive fun _ _ => marked _).mpr ⟨[],SignedSum.selected.mpr (List.nil_sublist _),(yes _).mpr ⟨ok,rfl⟩⟩

theorem witness : 0 < amount E p 1 ↔ bad E p := by
  unfold amount bad
  rw [positive fun _ _ => marked _]
  simp only [yes,SignedSum.selected]

theorem impossible (a : inside s E) (nd : s.Nodup) (w : bad E p) :
    ¬ ∃ q, proper E p q := by
  obtain ⟨D,m,⟨d,k⟩,r⟩ := w
  rintro ⟨q,h⟩
  have b : inside s D := fun x y u => a x y (m.subset u)
  have e := length_even b nd d k (q := q) (fun x y u => h x y (m.subset u))
  omega

theorem dichotomy (a : inside s E) (nd : s.Nodup) (p : V → Bool) :
    ((∃ q, proper E p q) ∧ amount E p 1 = 0 ∧ 0 < slice E p) ∨
    (bad E p ∧ amount E p 1 = amount E p 0 ∧ slice E p = 0) := by
  have r := difference E p
  have h := present E p
  have u := nonnegative a nd p
  have b : 0 ≤ amount E p 1 := nn (fun _ _ => marked _)
  by_cases k : 0 < amount E p 1
  · have w := witness.mp k
    have d : ¬ 0 < slice E p := mt (SignedSum.extend a nd p).mp (impossible a nd w)
    exact .inr ⟨w,by omega,by omega⟩
  · have t : 0 < slice E p := by omega
    exact .inl ⟨(SignedSum.extend a nd p).mp t,by omega,t⟩

theorem criterion (a : inside s E) (nd : s.Nodup) (p : V → Bool) :
    (∃ q, proper E p q) ↔ ¬ bad E p := by
  refine ⟨fun h w => impossible a nd w h,fun w => ?_⟩
  exact ((dichotomy a nd p).resolve_right fun h => w h.1).1

end Xinghan.Joint.Cancellation
