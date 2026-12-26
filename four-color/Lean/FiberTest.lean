import FiberSize
import ClauseSurgery

/-! 把对真实顶点颜色的要求编译成自由分量上的事件。静态失败的项必须先删。
边界、外部名字以及接触它们的分量都不提供自由位。 -/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

abbrev Box (V : Type) := V → Color → Prop

def Fits (B : Box V) (d : V → Color) := ∀ u, B u (d u)

def guard (E : V → V → Prop) (pin : V → Prop) (c : V → Color) (B : Box V) :=
  ∀ u, tag E pin c u = none → B u (c u)

def allowed (E : V → V → Prop) (pin : V → Prop) (c : V → Color)
    (B : Box V) : Clauses.Event (Key E pin c) :=
  fun i b => ∀ u, tag E pin c u = some i → B u (change (c u) b)

theorem fits_iff (B : Box V) (σ : Key E pin c → Bool) :
    Fits B (realize E pin c σ) ↔ guard E pin c B ∧ Clauses.Fires (allowed E pin c B) σ := by
  constructor
  · intro h
    exact ⟨fun i m => by simpa [realize,m,read,change] using h i,
      fun _ i m => by simpa [realize,m,read] using h i⟩
  · rintro ⟨hg,ha⟩ i
    cases h : tag E pin c i with
    | none => simpa [realize,h,read,change] using hg i h
    | some j => simpa [realize,h,read] using ha j i h

noncomputable def compile (E : V → V → Prop) (pin : V → Prop) (c : V → Color)
    (L : List (Box V)) := (Sieve.restrictTo L (guard E pin c)).map (allowed E pin c)

theorem hits_iff (L : List (Box V)) (σ : Key E pin c → Bool) :
    Sieve.hit (compile E pin c L) Clauses.Fires σ ↔ Sieve.hit L Fits (realize E pin c σ) := by
  constructor
  · rintro ⟨e,m,f⟩
    obtain ⟨B,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨mem,g⟩ := Clauses.mem_restrict.mp t
    exact ⟨B,mem,(fits_iff B σ).mpr ⟨g,f⟩⟩
  · rintro ⟨B,m,f⟩
    obtain ⟨g,a⟩ := (fits_iff B σ).mp f
    exact ⟨_,List.mem_map.mpr ⟨B,Clauses.mem_restrict.mpr ⟨m,g⟩,rfl⟩,a⟩

theorem exit_cell (hc : Proper E c) (L : List (Box V)) :
    Clauses.Exit (compile E pin c L) ↔ ∃ d, Cell E pin c d ∧ ¬ Sieve.hit L Fits d := by
  constructor
  · rintro ⟨σ,away⟩
    exact ⟨_,valid hc σ,mt (hits_iff L σ).mpr ((Clauses.avoids_iff _ _).mp away)⟩
  · rintro ⟨d,hd,free⟩
    obtain ⟨σ,rfl,_⟩ := (code_iff hc).mp hd
    exact ⟨σ,(Clauses.avoids_iff _ _).mpr (mt (hits_iff L σ).mp free)⟩

variable {l : List V}

noncomputable def covered (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop)
    (c : V → Color) (L : List (Box V)) : Int :=
  Sieve.full (Fixed.switchCube (ids support E c)) (compile E pin c L) Clauses.Fires

theorem strict_iff (support : ∀ i, ¬ pin i → i ∈ l) (L : List (Box V)) :
    covered support E c L < (2 : Int) ^ (ids support E c).length ↔
      Clauses.Exit (compile E pin c L) := by
  simpa only [covered,Fixed.cube_length,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl] using
    Clauses.full_lt_iff (compile E pin c L) (Fixed.cube_total (ids_all support E c))

theorem ie_surgery (support : ∀ i, ¬ pin i → i ∈ l) (L : List (Box V)) :
    covered support E c L < (2 : Int) ^ (ids support E c).length ↔
      Clauses.reduce (ids support E c) (compile E pin c L) = [] := by
  rw [strict_iff,Clauses.exit_iff_empty (ids_all support E c)]

end Xinghan.BitFiber
