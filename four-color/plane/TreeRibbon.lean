import TreeSeparate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

variable {d h : Fin n → Bool} {k : ℕ → Bool} {i₁ j₁ : Bool}

def sheet (t : Fin n → Bool) (x p y q : Bool) (i : ℕ) :=
  if _h₀ : i = 0 then x else if _h₁ : i = 1 then p
  else if a : i < n+2 then t ⟨i-2,by omega⟩
  else if i = n+2 then y else q

def areas (d : Fin n → Bool) := sheet d false true true false
def signsAt (h : Fin n → Bool) (i j : Bool) := sheet h i false j false

lemma at_four (t : Fin n → Bool) (x p y q : Bool) :
    sheet t x p y q 0 = x ∧ sheet t x p y q 1 = p ∧
    sheet t x p y q (n+2) = y ∧ sheet t x p y q (n+3) = q := by
  simp [sheet]

lemma at_inner (t : Fin n → Bool) (x p y q : Bool) (i : Fin n) :
    sheet t x p y q (i.val+2) = t i := by
  simp [sheet,i.isLt]

def ribbon (d h : Fin n → Bool) := List.ofFn (fun i => (d i,h i))

def twin (T U : Shape) (d h : Fin n → Bool) (i j : Bool) :=
  Strip T (false,i) (ribbon d h) (true,j) ∧
  Strip U (true,false) (ribbon d h) (false,false)

def lower {n : ℕ} (r : ℕ → Bool) : Fin n → Bool := fun i => r (i.val + 2)

lemma signs_low (h : Fin n → Bool) (i j : Bool) : lower (signsAt h i j) = h :=
  funext (at_inner h i false j false)

theorem twin_layout (t : Layout T 0 (places n) (n+2) E) (u : Layout U 1 (places n) (n+3) F)
    (d : Fin n → Bool) (r : ℕ → Bool) (p : r 1 = false) (q : r (n+3) = false) :
    twin T U d (lower r) (r 0) (r (n+2)) ↔ respects (E ++ F) (fun v => (areas d v,r v)) := by
  have b : (places n).map (fun v => (areas d v,r v)) = ribbon d (lower r) := by
    rw [places,List.map_ofFn,ribbon]
    congr 1
    funext i
    simp only [Function.comp_apply,areas,at_inner,lower]
  obtain ⟨a,c,f,g⟩ : corners (areas d) n := at_four _ _ _ _ _
  rw [respects_join,←check_layout t,←check_layout u,b]
  simp only [twin,a,c,f,g,p,q]

end Canopy

end Xinghan.Plane
