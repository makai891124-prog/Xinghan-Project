import ThirteenStarPair

/-! 把同一控制位两侧的实际行和进出映射绑在一起。 -/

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

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


structure StarRun (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (j : K G v x l c) (p₀ q₀ : Bool) where
  bad : ¬ DoubleUse G v
  out : P.outBC j
  ne : p₀ ≠ q₀
  ι : Bits G v x l c' → Bits G v x l c
  κ : Bits G v x l c' → Bits G v x l c
  ι' : Bits G v x l c'' → Bits G v x l c
  κ' : Bits G v x l c'' → Bits G v x l c
  go : P.bothSteps Q ι κ id
  go' : P.bothSteps R ι' κ' id
  h : P.rowSet j p₀ ι
  k : P.rowSet j q₀ κ
  h' : P.rowSet j q₀ ι'
  k' : P.rowSet j p₀ κ'

theorem Panel.star_run (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (bad : ¬ DoubleUse G v)
    (same : Same (lanePin x l) c c') (other : Same (lanePin x l) c c'')
    (pass : P.throughAll Q) (again : P.throughAll R)
    (out : P.outBC j) (ne : p₀ ≠ q₀)
    (spec : ∀ σ, (P.leads Q σ ↔ σ j = p₀) ∧ (P.leads R σ ↔ σ j ≠ p₀) ∧
      (P.comes Q σ ↔ σ j = q₀) ∧ (P.comes R σ ↔ σ j ≠ q₀)) :
    Nonempty (StarRun P Q R j p₀ q₀) := by
  obtain ⟨ι,κ,go,_,_,s,t⟩ := P.through_code Q bad same pass
  obtain ⟨ι',κ',go',_,_,s',t'⟩ := P.through_code R bad other again
  have two {a b d : Bool} (e : a ≠ b) : d ≠ a ↔ d = b := by
    cases a <;> cases b <;> cases d <;> simp_all
  have h : P.rowSet j p₀ ι := fun σ => (spec σ).1.symm.trans (s σ)
  have k : P.rowSet j q₀ κ := fun σ => (spec σ).2.2.1.symm.trans (t σ)
  have h' : P.rowSet j q₀ ι' := fun σ => ((spec σ).2.1.trans (two ne)).symm.trans (s' σ)
  have k' : P.rowSet j p₀ κ' := fun σ =>
    ((spec σ).2.2.2.trans (two (Ne.symm ne))).symm.trans (t' σ)
  exact ⟨⟨bad,out,ne,ι,κ,ι',κ',go,go',h,k,h',k'⟩⟩

variable (t : StarRun P Q R j p₀ q₀)

def StarRun.flip : StarRun P R Q j q₀ p₀ :=
  ⟨t.bad,t.out,Ne.symm t.ne,t.ι',t.κ',t.ι,t.κ,t.go',t.go,t.h',t.k',t.h,t.k⟩

theorem StarRun.cut_pair : P.cutPair j t.ι t.κ := ⟨t.out,p₀,q₀,t.ne,t.h,t.k⟩

noncomputable def StarRun.mark := P.sixFace Q j t.ι

noncomputable def StarRun.score (e : Face V) := t.mark e + t.flip.mark e

theorem StarRun.flip_score (e : Face V) : t.flip.score e = t.score e :=
  Int.add_comm _ _

theorem StarRun.pair (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) (hit : P.touches j (a,b,d)) :
    (P.slice Q t.ι a).paired (P.slice Q t.ι b) (P.slice Q t.ι d)
      (P.slice R t.ι' a) (P.slice R t.ι' b) (P.slice R t.ι' d) := by
  obtain ⟨ma,mb,md⟩ := P.star_near t.out ab bd da hit
  exact ⟨P.interchange t.out t.ne t.h t.k t.h' ma,
    P.interchange t.out t.ne t.h t.k t.h' mb,
    P.interchange t.out t.ne t.h t.k t.h' md⟩

theorem StarRun.law (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) :
    (P.slice Q t.ι a).sixLaw (P.slice Q t.ι b) (P.slice Q t.ι d) (t.mark (a,b,d)) :=
  P.six_law Q t.bad t.go t.cut_pair ab bd da

theorem StarRun.total (surf : Surface (cut G v).edge x fs) :
    ((P.star j fs).map t.mark).sum = 12 :=
  P.sum_star Q t.bad surf t.go t.cut_pair

theorem StarRun.both_total (surf : Surface (cut G v).edge x fs) :
    ((P.star j fs).map t.score).sum = 24 := by
  have add (xs : List (Face V)) : (xs.map t.score).sum =
      (xs.map t.mark).sum + (xs.map t.flip.mark).sum := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih,score]
      omega
  rw [add, t.total surf,t.flip.total surf]
  decide

theorem StarRun.bounds (surf : Surface (cut G v).edge x fs)
    {e : Face V} (m : e ∈ P.star j fs) :
    -2 ≤ t.score e ∧ t.score e ≤ 2 ∧
    (t.score e = 2 → (t.mark e = 2 ∧ t.flip.mark e = 0) ∨
      (t.mark e = 0 ∧ t.flip.mark e = 2)) ∧
    (t.score e = -2 → (t.mark e = -2 ∧ t.flip.mark e = 0) ∨
      (t.mark e = 0 ∧ t.flip.mark e = -2)) := by
  obtain ⟨a,b,d⟩ := e
  obtain ⟨m,k⟩ := List.mem_filter.mp m
  obtain ⟨ab,bd,da⟩ := surf.1 _ m
  exact ViewPair.signed_pair (t.pair ab bd da (of_decide_eq_true k))
    (t.law ab bd da) (t.flip.law ab bd da)

end Xinghan.Joint
