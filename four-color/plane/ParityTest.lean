import LightEdges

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

def bitValue (b : Bool) : Fin 2 := if b then 1 else 0

def readFirst (f : V → Hue) (j : V) := bitValue (f j).1

def linearBit (B : (V → Fin 2) → Fin 2) :=
  ∀ g h, B (fun j => g j + h j) = B g + B h

def onBlocks (H : Finset (V × V)) (g : V → Fin 2) :=
  ∀ ⦃j l⦄, connect (viaEdges H) j l → g j = g l

def visibleBit (H : Finset (V × V)) (B : (V → Fin 2) → Fin 2) :=
  ∃ g, onBlocks H g ∧ B g ≠ 0

lemma bit_pair (b : Bool) (k : Fin 2) :
    bitValue (b ^^ decide (k ≠ 0)) = bitValue b + k := by
  revert k b
  decide

theorem shift_test (h : linearBit B) (f : V → Hue) (g : V → Fin 2) :
    B (readFirst (shiftFirst (fun j => g j ≠ 0) f)) = B (readFirst f) + B g := by
  rw [←h]
  congr 1
  funext j
  simp only [readFirst,shiftFirst]
  rw [←bit_pair,decide_eq_decide.mpr (Iff.rfl : g j ≠ 0 ↔ g j ≠ 0)]

lemma zero_test (h : linearBit B) : B (fun _ => 0) = 0 := by
  have e := h (fun _ => 0) (fun _ => 0)
  simp at e
  exact e

variable [Fintype V]

lemma sector_size (H : Finset (V × V)) :
    (equalRows H).card = 4 ^ Nat.card (Sector H) := by
  let _ := Fintype.ofFinite (Sector H)
  have h := product_of_lists H (fun _ _ => True)
  have e : listedRows H (fun _ _ => True) = equalRows H := by
    ext f
    simp only [listed_mem,equalRows,Finset.mem_filter,Finset.mem_univ,true_and,
      implies_true,and_true]
  rw [e,availableProduct] at h
  rw [h,Nat.card_eq_fintype_card]
  have a (C : Sector H) :
      (Finset.univ.filter (commonList (fun _ _ => True) C)).card = 4 := by
    have q : Finset.univ.filter (commonList (fun _ _ => True) C) = Finset.univ := by
      ext j
      simp [commonList]
    rw [q,Finset.card_univ]
    decide
  simp only [a,Finset.prod_const,Finset.card_univ]

lemma blocks_of_row (m : f ∈ equalRows H) : onBlocks H (readFirst f) :=
  fun _ _ e => congrArg (fun v : Hue => bitValue v.1) (((equal_flat H).rows f).mp m e)

omit [Fintype V] in
lemma shift_blocks (k : onBlocks H g) :
    whole (connect (viaEdges H)) (fun j => g j ≠ 0) :=
  fun _ _ e d => mt ((k e).trans ·) d

end Xinghan.Plane
