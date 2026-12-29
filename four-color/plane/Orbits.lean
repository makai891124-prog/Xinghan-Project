import Fibre

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D T : Type}


/-! A state update is allowed to depend on the dart. "Returns" only checks
    the orbit of one of the three permutations at a time. -/
def stepMap (f : D → D) (u : D → T → T) (z : D × T) : D × T :=
  (f z.1,u z.1 z.2)

def Returns (f : D → D) (u : D → T → T) : Prop :=
  ∀ x a b, fconnect (stepMap f u) (x,a) (x,b) → a = b

variable {f : D → D} {u : D → T → T}

lemma project_path {a b : D × T} (h : fconnect (stepMap f u) a b) :
    fconnect f a.1 b.1 := by
  induction h with
  | refl => exact connect_refl _
  | tail _ h ih => exact connect_trans ih (connect_of_rel (congrArg Prod.fst h))

lemma by_labels {A : Type} (tag : D → T → A)
    (inj : ∀ x, Injective (tag x)) (loc : ∀ x t, tag (f x) (u x t) = tag x t) :
    Returns f u := by
  have inv {a b : D × T} (h : fconnect (stepMap f u) a b) :
      tag a.1 a.2 = tag b.1 b.2 := by
    induction h with
    | refl => rfl
    | tail _ h ih =>
      rw [← h]
      exact ih.trans (loc _ _).symm
  exact fun x a b h => inj x (inv h)

lemma stay (f : D → D) : @Returns D T f (fun _ t => t) :=
  by_labels (fun _ t => t) (fun _ => injective_id) (fun _ _ => rfl)

lemma more_orbits [Fintype D] [Fintype T] (hf : Injective f)
    (hF : Injective (stepMap f u)) (h : Returns f u) :
    fcard f Set.univ * Fintype.card T ≤ fcard (stepMap f u) Set.univ := by
  let j := surjInv (block_surj (frel f))
  have ri : RightInverse j (block (frel f)) := surjInv_eq (block_surj (frel f))
  let g : Parts (frel f) × T → Parts (frel (stepMap f u)) :=
    fun x => block _ (j x.1,x.2)
  have inj : Injective g := by
    rintro ⟨x,t⟩ ⟨y,v⟩ he
    have hx : fconnect (stepMap f u) (j x,t) (j y,v) :=
      (block_eq (fconnect_sym hF) _ _).mp he
    have eq : block (frel f) (j x) = block (frel f) (j y) :=
      (block_eq (fconnect_sym hf) _ _).mpr (project_path hx)
    rw [ri x,ri y] at eq
    subst y
    exact Prod.ext rfl (h _ _ _ hx)
  have hle := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,count_parts,count_parts] at hle
  exact hle

lemma return_two (hf : ∀ x, f (f x) = x ∧ f x ≠ x)
    (ht : ∀ x t, u (f x) (u x t) = t) : Returns f u := by
  intro x a b h
  let z : D × T := (x,a)
  let F := stepMap f u
  have end2 : F (F z) = z := Prod.ext (hf x).1 (ht x a)
  have pair {y : D × T} (hy : fconnect F z y) : y = z ∨ y = F z := by
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      rw [← e]
      rcases ih with h0|h1
      · exact Or.inr (congrArg F h0)
      · exact Or.inl ((congrArg F h1).trans end2)
  rcases pair h with he|he
  · exact (congrArg Prod.snd he).symm
  · exact False.elim ((hf x).2 (congrArg Prod.fst he).symm)

lemma return_three (hf : ∀ x, f (f (f x)) = x ∧ f x ≠ x)
    (ht : ∀ x t, u (f (f x)) (u (f x) (u x t)) = t) : Returns f u := by
  intro x a b h
  let z : D × T := (x,a)
  let F := stepMap f u
  have end3 : F (F (F z)) = z := Prod.ext (hf x).1 (ht x a)
  have orbit {y : D × T} (hy : fconnect F z y) :
      y = z ∨ y = F z ∨ y = F (F z) := by
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      rw [← e]
      rcases ih with h0|h1|h2
      · exact Or.inr (Or.inl (congrArg F h0))
      · exact Or.inr (Or.inr (congrArg F h1))
      · exact Or.inl ((congrArg F h2).trans end3)
  rcases orbit h with he|he|he
  · exact (congrArg Prod.snd he).symm
  · exact False.elim ((hf x).2 (congrArg Prod.fst he).symm)
  · have he' : x = f (f x) := congrArg Prod.fst he
    exact False.elim ((hf x).2 ((congrArg f he').trans (hf x).1))

end Xinghan.Plane
