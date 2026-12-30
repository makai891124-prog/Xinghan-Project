import TreeStrand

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

variable {β : Type} {G : Finset (β → Bool)}

def ternaryClosed (G : Finset (β → Bool)) :=
  ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, over c (over a b) ∈ G

def off (G : Finset (β → Bool)) (i : β) := G.filter (fun a => a i = false)

lemma closed_off (k : ternaryClosed G) (i : β) : ternaryClosed (off G i) := by
  intro a x b y c z
  simp only [off,Finset.mem_filter] at x y z ⊢
  exact ⟨k a x.1 b y.1 c z.1,by simp [over,x.2,y.2,z.2]⟩

lemma halve (k : ternaryClosed G) (i : β) {a b : β → Bool}
    (f : a ∈ G) (g : b ∈ G) (e : a i ≠ b i) :
    (off G i).card + (off G i).card = G.card := by
  let m := over a b
  have t : m i = true := (show ∀ a b : Bool, a ≠ b → (a ^^ b) = true by decide) _ _ e
  have r : (off G i).card = (G.filter fun c => ¬ c i = false).card := by
    apply Finset.card_bij (fun c _ => over c m)
    · intro c h
      obtain ⟨u,v⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨k _ f _ g _ u,by change (c i ^^ m i) ≠ false; simp [t,v]⟩
    · intro c _ d _ h
      exact (over_over c m).symm.trans ((congrArg (over · m) h).trans (over_over d m))
    intro c h
    obtain ⟨u,v⟩ := Finset.mem_filter.mp h
    refine ⟨over c m,Finset.mem_filter.mpr ⟨k _ f _ g _ u,?_⟩,over_over c m⟩
    change (c i ^^ m i) = false
    simp [t,show c i = true by simpa using v]
  calc
    _ = (off G i).card + (G.filter fun c => ¬ c i = false).card := congrArg _ r
    _ = _ := Finset.card_filter_add_card_filter_not _

theorem closed_power (k : ternaryClosed G) (h : 0 < G.card) : ∃ i : ℕ, G.card = 2^i := by
  generalize m : G.card = n at h
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases e : 1 < G.card
    · obtain ⟨a,f,b,g,t⟩ := Finset.one_lt_card.mp e
      obtain ⟨i,s⟩ := Function.ne_iff.mp t
      have r := halve k i f g s
      obtain ⟨j,v⟩ := ih (off G i).card (by omega) (closed_off k i) rfl (by omega)
      exact ⟨j+1,by rw [←m,←r,v,pow_succ,Nat.mul_two]⟩
    exact ⟨0,by rw [pow_zero]; omega⟩

end Canopy

end Xinghan.Plane
