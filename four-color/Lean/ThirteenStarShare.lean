import ThirteenStarSum

/-! 入口分别算给它指向的顶点。同一面的一个方向至多有一个入口。 -/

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


variable (t : StarRun P Q R j p₀ q₀)

def StarRun.claim (e : Edge V) := t.blue e.2 ∧ (P.frame e.1).ad

noncomputable def StarRun.arrows (fs : List (Face V)) :=
  (fs.flatMap sides).filter (fun e => decide (t.claim e))

theorem StarRun.no_outer (p : t.blue u) : ¬(P.frame u).ad :=
  fun ad => (P.frame_good _).mp ad (t.out _ p.1).1

theorem StarRun.marked (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (m : CyclicFace fs a b d) (h : t.claim (d,a)) :
    t.mark (a,b,d) = 2 := by
  have h' := t.pair (edges_of_cyclic surf m).1 (edges_of_cyclic surf m).2.1
    (edges_of_cyclic surf m).2.2 (.inl h.1.1)
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  exact (ViewPair.first_full h' (t.law ab bd da) (t.flip.law ab bd da)
    h.1.2 (t.outer_now h.2) (t.full_cyclic ((t.tight surf).mp len) m (.inl h.1.1))).1

theorem StarRun.one_claim (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (m : (a,b,d) ∈ fs) :
    ((sides (a,b,d)).filter (fun e => decide (t.claim e))).length ≤
      (if P.touches j (a,b,d) ∧ t.mark (a,b,d) = 2 then 1 else 0) := by
  have y : CyclicFace fs a b d := .inl m
  have xy (u z w : V) : t.claim (u,z) → ¬ t.claim (z,w) :=
    fun h k => t.no_outer h.1 k.2
  have rot (u z w : V) : t.mark (u,z,w) = t.mark (z,w,u) := by
    simp only [mark,Panel.sixFace]
    omega
  by_cases p : t.claim (d,a)
  · have r := t.marked surf len y p
    have touch : P.touches j (a,b,d) := .inl p.1.1
    simp [sides,p,touch,r,xy _ _ b p,mt (xy b d a) (not_not.mpr p)]
  by_cases q : t.claim (a,b)
  · have r := (rot a b d).trans (t.marked surf len (cyclic_next y) q)
    have touch : P.touches j (a,b,d) := .inr (.inl q.1.1)
    simp [sides,p,q,touch,r,xy _ _ d q]
  by_cases s : t.claim (b,d)
  · have r := (rot d a b).symm.trans (t.marked surf len (cyclic_next (cyclic_next y)) s)
    have touch : P.touches j (a,b,d) := .inr (.inr s.1.1)
    simp [sides,p,q,s,touch,r]
  simp [sides,p,q,s]

theorem StarRun.at_most_six (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) : (t.arrows fs).length ≤ 6 := by
  have count (L : List (Face V)) (sub : L ⊆ fs) : (t.arrows L).length ≤ t.hits L := by
    induction L with
    | nil => simp [arrows,hits,Panel.star]
    | cons a l ih =>
      obtain ⟨a,b,d⟩ := a
      have h := t.one_claim surf len (sub List.mem_cons_self)
      have k := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      unfold arrows hits Panel.star at k ⊢
      rw [List.flatMap_cons,List.filter_append,List.length_append]
      by_cases r : P.touches j (a,b,d) <;> by_cases n : t.mark (a,b,d) = 2 <;>
        simp only [r,n,and_true,and_false,ite_true,ite_false] at h <;>
        simp [r,n] at k ⊢ <;> omega
  rw [← t.half_hits surf len]
  exact count _ (fun _ m => m)

theorem StarRun.share (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (q : t.blue z) :
    P.degreeAD fs u + (if u = z then 0 else P.degreeAD fs z) ≤ 6 := by
  have f (e : Edge V) : P.into u e → t.claim e := fun h => ⟨h.1.symm ▸ p,h.2⟩
  have g (e : Edge V) : P.into z e → t.claim e := fun h => ⟨h.1.symm ▸ q,h.2⟩
  have h (es : List (Edge V)) :
      (es.filter (fun e => decide (P.into u e))).length +
        (if u = z then 0 else (es.filter (fun e => decide (P.into z e))).length) ≤
      (es.filter (fun e => decide (t.claim e))).length := by
    induction es with
    | nil => simp
    | cons e l ih =>
      have k : P.into u e → P.into z e → u = z := fun h g => h.1.symm.trans g.1
      by_cases a : P.into u e <;> by_cases b : P.into z e
      · simp [b,f e a,k a b] at ih ⊢
        exact ih
      · by_cases t' : u = z <;> simp [a,b,f e a,t'] at ih ⊢ <;> omega
      · by_cases t' : u = z <;> simp [a,b,g e b,t'] at ih ⊢ <;> omega
      by_cases c : t.claim e <;> simp [a,b,c] <;> omega
  exact Nat.le_trans (h _) (t.at_most_six surf len)

end Xinghan.Joint
