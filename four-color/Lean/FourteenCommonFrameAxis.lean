import FourteenAxisBudgetResult

/-! 多块整图在同一时刻同一标架下保留各自标签。阈值是否存在只依赖正负两组的相对次序。 -/

namespace Xinghan.Joint.CommonFrame

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open RotatingField (half sheet)
variable {X F R I : Type} [LE R] {L : List X} {π : X → R} {σ : X → Bool}
  {H : F → X → R × R} {f : X → Color} {j : F} {a b t : R}

def fits (π : X → R) (σ : X → Bool) (L : List X) (t : R) :=
  ∀ p, p ∈ L → half (σ p) t (π p)

def ordered (π : X → R) (σ : X → Bool) (L : List X) :=
  ∀ p, p ∈ L → ∀ q, q ∈ L → σ p = false → σ q = true → π p ≤ π q

noncomputable def update (t : R) (k : Bool) (v : R) :=
  if k then (if t ≤ v then t else v) else (if v ≤ t then t else v)

noncomputable def center (d : R) (π : X → R) (σ : X → Bool) : List X → R
  | [] => d
  | p :: L => update (center d π σ L) (σ p) (π p)

variable (transR : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c)
  (total : ∀ a b : R, a ≤ b ∨ b ≤ a)

include transR in
theorem before (h : fits π σ L t) : ordered π σ L := by
  intro p u q v e k
  have a := h p u
  have b := h q v
  rw [e] at a
  rw [k] at b
  exact transR _ _ _ a b

include total in
theorem appends (k : Bool) (t v : R) : half k (update t k v) v := by
  have r := (total v v).elim id id
  cases k <;> simp only [half,update,Bool.false_eq_true,ite_true,ite_false] <;>
    split <;> assumption

include transR total in
theorem holds {i j : Bool} {t a b : R}
    (u : half j t b) (p : i = false → j = true → a ≤ b)
    (q : j = false → i = true → b ≤ a) : half j (update t i a) b := by
  cases i <;> cases j <;>
    simp only [half,update,Bool.false_eq_true,ite_true,ite_false] at u ⊢ <;> split
  · exact u
  · exact transR _ _ _ u ((total a t).resolve_left (by assumption))
  · exact u
  · exact p rfl rfl
  · exact u
  · exact q rfl rfl
  · exact u
  exact transR _ _ _ ((total t a).resolve_left (by assumption)) u

include transR total in
theorem build (d : R) (h : ordered π σ L) : fits π σ L (center d π σ L) := by
  induction L with
  | nil => intro p k; cases k
  | cons p L ih =>
    have a := ih (fun u b v c => h u (List.mem_cons_of_mem _ b)
      v (List.mem_cons_of_mem _ c))
    intro q e
    rw [center]
    rcases List.mem_cons.mp e with rfl|k
    · exact appends total _ _ _
    exact holds transR total (a q k)
      (h _ (List.mem_cons_self) _ (List.mem_cons_of_mem _ k))
      (h _ (List.mem_cons_of_mem _ k) _ (List.mem_cons_self))

include transR total in
theorem iff_exists (d : R) : (∃ t, fits π σ L t) ↔ ordered π σ L :=
  ⟨fun ⟨_,u⟩ => before transR u,fun h => ⟨_,build transR total d h⟩⟩

end Xinghan.Joint.CommonFrame
