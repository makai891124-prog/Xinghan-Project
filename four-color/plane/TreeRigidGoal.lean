import TreeTightSeam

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


lemma shared_reverse (h : shared T U) : shared U T :=
  let ⟨x,j,k⟩ := h
  ⟨x,k,j⟩

lemma shared_back (h : shared (rebase T) (rebase U)) : shared T U := by
  obtain ⟨x,i,j⟩ := h
  obtain ⟨a,g⟩ := parses_run.mp i
  obtain ⟨b,k⟩ := parses_run.mp j
  obtain rfl := run_unique g k
  obtain ⟨s,y,rfl,u⟩ := rebase_run g
  obtain ⟨t,z,e,v⟩ := rebase_run k
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  exact ⟨_,parses_run.mpr ⟨_,u⟩,parses_run.mpr ⟨_,v⟩⟩

def EveryOrigin (T U : Shape) :=
  ∀ i : ℕ, RigidSide (rebase^[i] T) (rebase^[i] U)

lemma all_stiff (j : through (deg T - 1)) (z : ¬shared T U) : EveryOrigin T U := by
  intro i
  induction i generalizing T U with
  | zero => exact stiff j z
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih (T:=rebase T) (U:=rebase U) (by rw [rebase_deg]; exact j) (fun h => z (shared_back h))

def RigidGoal : Prop := ∀ T U : Shape, deg T = deg U →
  EveryOrigin T U → EveryOrigin U T → shared T U

theorem rigid_suffices (g : RigidGoal) : TreeGoal := by
  intro T U e
  generalize l : deg T = n
  induction n using Nat.strong_induction_on generalizing T U with
  | h n ih =>
    by_cases v : n = 0
    · cases T <;> cases U <;> simp only [deg] at e l
      · exact ⟨[0],parses_run.mpr ⟨_,.tip _⟩,parses_run.mpr ⟨_,.tip _⟩⟩
      all_goals omega
    have j : through (deg T-1) := by
      intro A B d a
      exact ih (deg A) (by omega) (T:=A) (U:=B) a rfl
    by_contra z
    have k : through (deg U-1) := by rw [←e]; exact j
    exact z (g T U e (all_stiff j z) (all_stiff k (fun s => z (shared_reverse s))))

theorem rigid_iff : RigidGoal ↔ TreeGoal :=
  ⟨rigid_suffices,fun h T U e _ _ => h T U e⟩

end Canopy

end Xinghan.Plane
