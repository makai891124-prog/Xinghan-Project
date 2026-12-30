import TreeRotatePorts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}


def canCap (J : List Digit → Digit → Prop) (i : Fin 5) :=
  adjacent5 J i ∨ diagonal5 J i ∨ diagonal5 J (nxt i) ∨ diagonal5 J (nxt (nxt (nxt i)))

lemma stem_one (k : Run stem u 1) : u = [0,2] ∨ u = [2,0] := by
  obtain ⟨a,b,h,rfl,v⟩ := stem_run.mp k
  have s : ∀ a b : Digit, a ≠ b → 1 = -a-b → (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) := by decide
  rcases s a b h v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  exact .inr rfl

lemma stem_two (k : Run stem u 2) : u = [0,1] ∨ u = [1,0] := by
  obtain ⟨a,b,h,rfl,v⟩ := stem_run.mp k
  have s : ∀ a b : Digit, a ≠ b → 2 = -a-b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide
  rcases s a b h v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl rfl
  exact .inr rfl

lemma one_cap (s : SymmetricPorts J) (k : AllCaps 4 J) : canCap J 1 := by
  obtain ⟨u,a,r,j⟩ := k (fork stem stem) rfl
  cases r with
  | @join _ _ x y b c l r i =>
    obtain ⟨σ,t,g,h⟩ := rename_two (c:=1) (d:=2) i (by decide)
    have p := rename_run t l
    have q := rename_run t r
    have w := s t j
    rw [List.map_append,t.gate,g,h] at w
    rw [g] at p
    rw [h] at q
    rcases stem_one p with e|e <;> rcases stem_two q with f|f <;> rw [e,f] at w
    · exact Or.inr (.inr (.inl (register_swap s 1 3 w)))
    · exact Or.inl w
    · exact Or.inr (.inr (.inr w))
    exact Or.inr (.inl (register_swap s 0 2 w))

lemma next_cap (J : List Digit → Digit → Prop) (i : Fin 5) :
    canCap (shiftPorts J) i ↔ canCap J (nxt i) := by
  simp only [canCap,adjacent5,diagonal5,shift_register]

theorem caps_from_trees (s : SymmetricPorts J) (k : AllCaps 4 J) :
    FiveCaps (adjacent5 J) (diagonal5 J) := by
  have go (n : ℕ) (J : List Digit → Digit → Prop) (s : SymmetricPorts J) (k : AllCaps 4 J) :
      canCap J (nxt^[n] 1) := by
    induction n generalizing J with
    | zero => exact one_cap s k
    | succ n ih =>
      rw [Function.iterate_succ_apply',←next_cap]
      exact ih _ (shift_symm s) (shift_caps k)
  intro i
  rcases around_five 1 i with rfl|rfl|rfl|rfl|rfl
  · exact go 0 J s k
  · exact go 1 J s k
  · exact go 2 J s k
  · exact go 3 J s k
  exact go 4 J s k

end Canopy

end Xinghan.Plane
