import SeamGraph

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary


open Classical
variable {n m k : ℕ} {K : Type} [Field K]

def supported (K : Type) [Field K] (P : Word n → Prop) : Submodule K (Table K n) where
  carrier := {f | ∀ x, ¬ P x → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb x hx := by simp [ha x hx,hb x hx]
  smul_mem' a f hf x hx := by simp [hf x hx]

lemma supported_mem {P : Word n → Prop} {f : Table K n} :
    f ∈ supported K P ↔ ∀ x, ¬P x → f x = 0 := Iff.rfl

def restrictWord (K : Type) [Field K] (P : Word n → Prop) :
    supported K P ≃ₗ[K] ({x // P x} → K) where
  toFun f x := f.1 x.1
  invFun a := ⟨(fun x => if h : P x then a ⟨x,h⟩ else 0),
    fun x hx => dite_eq_right hx⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : P x
    · simp [h]
    · simp [h,supported_mem.mp f.2 x h]
  right_inv a := by
    funext x
    simp [x.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supported_rank (K : Type) [Field K] (P : Word n → Prop) [DecidablePred P] :
    Module.finrank K (supported K P) = Fintype.card {x // P x} :=
  (restrictWord K P).finrank_eq.trans (Module.finrank_pi K)

theorem supported_inf (K : Type) [Field K] (P Q : Word n → Prop) :
    supported K P ⊓ supported K Q = supported K (fun x => P x ∧ Q x) := by
  ext f
  rw [Submodule.mem_inf,supported_mem,supported_mem,supported_mem]
  constructor
  · rintro ⟨h,k⟩ x hx
    by_cases hp : P x
    · exact k x (fun hq => hx ⟨hp,hq⟩)
    · exact h x hp
  · intro h
    exact ⟨fun x hx => h x (fun a => hx a.1), fun x hx => h x (fun a => hx a.2)⟩

def atom (K : Type) [Field K] (x : Word n) : Table K n :=
  fun y => if x = y then 1 else 0

lemma supported_le {P : Word n → Prop} {V : Submodule K (Table K n)}
    (h : ∀ x, P x → atom K x ∈ V) : supported K P ≤ V := by
  intro f hf
  have eq : f = ∑ x, f x • atom K x := by
    funext y
    simp [atom,Finset.sum_apply]
  rw [eq]
  apply V.sum_mem
  intro x _
  by_cases hp : P x
  · exact V.smul_mem _ (h x hp)
  · simp [supported_mem.mp hf x hp]

def Side.extendsWord (s : Side n m) (x : Word n) : Prop := ∃ y, s.Proper x y

abbrev Side.intersect (s : Side n m) (t : Side n k) :=
  {x : Word n // s.extendsWord x ∧ t.extendsWord x}

end Xinghan.Boundary
