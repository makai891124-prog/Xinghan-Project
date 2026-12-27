import ThirteenSharedFace

/-! 将两份分别为二的边界和同时放在同一张面表上。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}

noncomputable def Panel.combined (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (j : K G v x l c)
    (ι : Bits G v x l c' → Bits G v x l c) (ι' : Bits G v x l c'' → Bits G v x l c)
    (e : Face V) :=
  P.faceSpin Q j ι e + P.faceSpin R j ι' e

theorem Panel.combined_four (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs)
    (go : P.bothSteps Q ι κ id) (go' : P.bothSteps R ι' κ' id)
    (out : P.outBC j) (ne : p₀ ≠ q₀)
    (h : P.rowSet j p₀ ι) (k : P.rowSet j q₀ κ)
    (h' : P.rowSet j q₀ ι') (k' : P.rowSet j p₀ κ') :
    (fs.filter (fun e => P.combined Q R j ι ι' e == 1)).length =
      (fs.filter (fun e => P.combined Q R j ι ι' e == -1)).length + 4 ∧
    (∀ e ∈ fs, P.combined Q R j ι ι' e ≠ 0 →
      (P.faceSpin Q j ι e = 0 ↔ P.faceSpin R j ι' e ≠ 0)) ∧
    (∀ e ∈ fs, P.combined Q R j ι ι' e = 1 →
      P.sink Q j ι e.1 e.2.1 e.2.2 ∨ P.sink R j ι' e.1 e.2.1 e.2.2) := by
  have sum (xs : List (Face V)) : (xs.map (P.combined Q R j ι ι')).sum =
      (xs.map (P.faceSpin Q j ι)).sum + (xs.map (P.faceSpin R j ι')).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,combined]
      omega
  have one (e : Face V) (m : e ∈ fs) :
      (P.combined Q R j ι ι' e = 0 ∨
        P.combined Q R j ι ι' e = 1 ∨ P.combined Q R j ι ι' e = -1) ∧
      (P.combined Q R j ι ι' e ≠ 0 →
        (P.faceSpin Q j ι e = 0 ↔ P.faceSpin R j ι' e ≠ 0)) ∧
      (P.combined Q R j ι ι' e = 1 →
        P.sink Q j ι e.1 e.2.1 e.2.2 ∨ P.sink R j ι' e.1 e.2.1 e.2.2) := by
    obtain ⟨ab,bd,da⟩ := surf.1 e m
    have s := P.spin_law Q bad go ⟨out,p₀,q₀,ne,h,k⟩ ab bd da
    have r := P.spin_law R bad go' ⟨out,q₀,p₀,Ne.symm ne,h',k'⟩ ab bd da
    have p := P.no_same_sign Q R out ne h k h' ab bd da
    have n := P.no_same_sign Q R out ne h k h' ((cut G v).symm ab) ((cut G v).symm da)
      ((cut G v).symm bd)
    unfold combined faceSpin
    grind only
  refine ⟨?_,fun e m => (one e m).2.1,fun e m => (one e m).2.2⟩
  have eq := signed_faces (P.combined Q R j ι ι') fs (fun e m => (one e m).1)
  rw [sum,P.total_spin Q j ι bad surf,P.total_spin R j ι' bad surf] at eq
  omega

/-- 仅假定两个小块在控制位上相反，不预设别处顶点或路径互不相交。 -/
theorem Panel.four_occurrences (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (bad : ¬ DoubleUse G v) (surf : Surface (cut G v).edge x fs)
    (same : Same (lanePin x l) c c') (other : Same (lanePin x l) c c'')
    (pass : P.throughAll Q) (again : P.throughAll R)
    (out : P.outBC j) (ne : p₀ ≠ q₀)
    (spec : ∀ σ, (P.leads Q σ ↔ σ j = p₀) ∧ (P.leads R σ ↔ σ j ≠ p₀) ∧
      (P.comes Q σ ↔ σ j = q₀) ∧ (P.comes R σ ↔ σ j ≠ q₀)) :
    ∃ ι κ ι' κ', P.bothSteps Q ι κ id ∧ P.bothSteps R ι' κ' id ∧
      P.cutPair j ι κ ∧ P.cutPair j ι' κ' ∧
      (fs.filter (fun e => P.combined Q R j ι ι' e == 1)).length =
        (fs.filter (fun e => P.combined Q R j ι ι' e == -1)).length + 4 ∧
      (∀ e ∈ fs, P.combined Q R j ι ι' e ≠ 0 →
        (P.faceSpin Q j ι e = 0 ↔ P.faceSpin R j ι' e ≠ 0)) ∧
      (∀ e ∈ fs, P.combined Q R j ι ι' e = 1 →
        P.sink Q j ι e.1 e.2.1 e.2.2 ∨ P.sink R j ι' e.1 e.2.1 e.2.2) := by
  obtain ⟨ι,κ,go,_,_,s,t⟩ := P.through_code Q bad same pass
  obtain ⟨ι',κ',go',_,_,s',t'⟩ := P.through_code R bad other again
  have two {a b d : Bool} (e : a ≠ b) : d ≠ a ↔ d = b := by
    cases a <;> cases b <;> cases d <;> simp_all
  have h : P.rowSet j p₀ ι := fun σ => (spec σ).1.symm.trans (s σ)
  have k : P.rowSet j q₀ κ := fun σ => (spec σ).2.2.1.symm.trans (t σ)
  have h' : P.rowSet j q₀ ι' := fun σ => ((spec σ).2.1.trans (two ne)).symm.trans (s' σ)
  have k' : P.rowSet j p₀ κ' := fun σ =>
    ((spec σ).2.2.2.trans (two (Ne.symm ne))).symm.trans (t' σ)
  exact ⟨ι,κ,ι',κ',go,go',⟨out,p₀,q₀,ne,h,k⟩,⟨out,q₀,p₀,Ne.symm ne,h',k'⟩,
    P.combined_four Q R bad surf go go' out ne h k h' k'⟩

end Xinghan.Joint
