import TreeOrder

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

/-- Boundary order X < P < shared vertices < Y < Q. -/
def frame (E F : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  (∀ e ∈ E, bound 0 (n+2) e) ∧ (∀ e ∈ E, ∀ f ∈ E, nested e f) ∧
  (∀ e ∈ F, bound 1 (n+3) e) ∧ (∀ e ∈ F, ∀ f ∈ F, nested e f)

theorem layout_frame (t : Layout T 0 (places n) (n+2) E) (u : Layout U 1 (places n) (n+3) F) :
    frame E F n :=
  ⟨all_inside t (places_sorted n).1,no_cross t (places_sorted n).1,
   all_inside u (places_sorted n).2,no_cross u (places_sorted n).2⟩

def corners (D : ℕ → Bool) (n : ℕ) : Prop :=
  D 0 = false ∧ D 1 = true ∧ D (n+2) = true ∧ D (n+3) = false

def past (i v : ℕ) : ℤ := if i < v then 1 else 0

def flatOn (E : List (ℕ × ℕ)) (D : ℕ → Bool) (m : ℕ → ℤ) : Prop :=
  ∀ e ∈ E, D e.1 = true → D e.2 = true → m e.1 = m e.2

lemma flat_zero (E : List (ℕ × ℕ)) (D : ℕ → Bool) : flatOn E D (fun _ => 0) :=
  fun _ _ _ _ => rfl

lemma flat_arc (o : ∀ e ∈ E, bound X Y e) (h : ∀ e ∈ E, ∀ f ∈ E, nested e f) (g : e ∈ E)
    (s : D e.1 = false) (t : D e.2 = false) :
    flatOn E D (fun v => past e.1 v - past e.2 v) := by
  intro f k a b
  have p : e.1 ≠ f.1 := by intro i; rw [i,a] at s; contradiction
  have q : e.2 ≠ f.1 := by intro i; rw [i,a] at t; contradiction
  have r : e.1 ≠ f.2 := by intro i; rw [i,b] at s; contradiction
  have m : e.2 ≠ f.2 := by intro i; rw [i,b] at t; contradiction
  have v := h e g f k
  have w := (o e g).2.1
  have d := (o f k).2.1
  unfold nested at v
  dsimp only [past]
  split_ifs <;> omega

/-- Two additive contributions, one for each page of the drawing.
    Only existence is recorded. Addition concatenates endpoint differences. -/
def link (E F : List (ℕ × ℕ)) (n : ℕ) (D : ℕ → Bool) (i j : ℕ) : Prop :=
  ∃ a b : ℕ → ℤ, flatOn E D a ∧ flatOn F D b ∧ a (n+2) = 0 ∧ b 1 = 0 ∧
    ∀ v, a v + b v = past i v - past j v

lemma link_self (E F : List (ℕ × ℕ)) (n : ℕ) (D : ℕ → Bool) (i : ℕ) :
    link E F n D i i :=
  ⟨_,_,flat_zero _ _,flat_zero _ _,rfl,rfl,fun v => by simp⟩

lemma link_reverse (k : link E F n D i j) : link E F n D j i := by
  obtain ⟨a,b,s,t,u,v,w⟩ := k
  exact ⟨fun y => -a y,fun y => -b y,fun e k h g => congrArg Neg.neg (s e k h g),
    fun e k h g => congrArg Neg.neg (t e k h g),by simp [u],by simp [v],
    fun i => by simp only [←neg_add,w,neg_sub]⟩

lemma link_add (k : link E F n D i j) (l : link E F n D j X) : link E F n D i X := by
  obtain ⟨a,b,s,t,u,v,w⟩ := k
  obtain ⟨c,d,p,q,r,m,j⟩ := l
  refine ⟨fun z => a z + c z,fun z => b z + d z,?_,?_,by simp [u,r],
    by simp [v,m],?_⟩
  · intro e f h g
    simp only [s e f h g,p e f h g]
  · intro e f h g
    simp only [t e f h g,q e f h g]
  intro z
  dsimp only
  have i := w z
  have l := j z
  omega

end Canopy

end Xinghan.Plane
