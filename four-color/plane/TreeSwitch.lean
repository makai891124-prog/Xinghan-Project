import TreeRibbon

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

def over {β : Type} (h m : β → Bool) : β → Bool := fun i => h i ^^ m i

lemma over_over {β : Type} (h m : β → Bool) : over (over h m) m = h := by
  funext i
  exact (show ∀ a b : Bool, (a ^^ b ^^ b) = a by decide) _ _

lemma signs_toggle (v : ℕ → Prop) (b : complete E (stays D v)) (r : ℕ → Bool) :
    respects E (fun a => (D a,r a ^^ decide (v a))) ↔ respects E (fun a => (D a,r a)) := by
  have k : ∀ a c i j : Bool, a = c → ((i ^^ a) = (j ^^ c) ↔ i = j) := by decide
  have t : ∀ e ∈ E, ((D e.1,r e.1 ^^ decide (v e.1)) ≠ (D e.2,r e.2 ^^ decide (v e.2))) ↔
      (D e.1,r e.1) ≠ (D e.2,r e.2) := by
    intro e g
    by_cases w : D e.1 = D e.2
    · have y : decide (v e.1) = decide (v e.2) := by simp [b e g w]
      simp only [ne_eq,Prod.mk.injEq,k _ _ _ _ y]
    simp [w]
  exact ⟨fun f e g => (t e g).mp (f e g),fun f e g => (t e g).mpr (f e g)⟩

theorem page_switch (t : Layout T 0 (places n) (n+2) E) (u : Layout U 1 (places n) (n+3) F)
    (d : Fin n → Bool) (v : ℕ → Prop) (b : changes E F n (areas d) v)
    (h : Fin n → Bool) (i j : Bool) :
    twin T U d (over h (fun z => decide (v (z.val+2))))
      (i ^^ decide (v 0)) (j ^^ decide (v (n+2))) ↔ twin T U d h i j := by
  obtain ⟨a,p,f,q⟩ := at_four h i false j false
  let r := signsAt h i j
  let s := fun z => r z ^^ decide (v z)
  have o := twin_layout t u d r p q
  change r 0 = _ at a
  change r (n+2) = _ at f
  rw [a,f,show lower r = h from signs_low h i j] at o
  have w := twin_layout t u d s (by simp [s,show r 1 = _ from p,b.2.1])
    (by simp [s,show r (n+3) = _ from q,b.2.2.1])
  have e : lower s = over h (fun z => decide (v (z.val+2))) := by
    funext z
    simp only [lower,s,r,signsAt,at_inner,over]
  rw [e,show s 0 = _ from congrArg (· ^^ decide (v 0)) a,
    show s (n+2) = _ from congrArg (· ^^ decide (v (n+2))) f] at w
  exact w.trans ((signs_toggle v b.1 r).trans o.symm)

theorem fixed_switch (g : deg T = n) (a : deg U = n) (d : Fin n → Bool) :
    ∃ (m : Fin n → Bool) (k : Bool), ∀ h i j,
      twin T U d (over h m) (i ^^ k) (j ^^ (!k)) ↔ twin T U d h i j := by
  obtain ⟨_,t⟩ := draw T 0 (n+2) (S:=places n) (by rw [places,List.length_ofFn,g])
  obtain ⟨_,u⟩ := draw U 1 (n+3) (S:=places n) (by rw [places,List.length_ofFn,a])
  obtain ⟨v,p⟩ := one_corner (layout_frame t u) (show corners (areas d) n from at_four _ _ _ _ _)
  have w : decide (v (n+2)) = !decide (v 0) := by
    simp [p.2.2.2]
  refine ⟨fun z => decide (v (z.val+2)),decide (v 0),fun h i j => ?_⟩
  rw [←w]
  exact page_switch t u d v p h i j

end Canopy

end Xinghan.Plane
