import TenInner

/-!
# 从奇整数读数取出一条不重复顶点的奇积分闭路
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

variable {R : V → V → Prop} {W : V → V → Int}

theorem parity_potential (symm : ∀ u z, R u z → R z u)
    (skew : ∀ u z, W u z = - W z u)
    (even : ∀ v p, Travel R v v p → 2 ∣ lineSum W p) :
    ∃ ψ : V → Int, ∀ u z, R u z → 2 ∣ W u z - (ψ z - ψ u) := by
  let route := fun u => choose (to_base R u)
  have root (u) : Travel R u (baseOf R u) (route u) := choose_spec (to_base R u)
  refine ⟨fun u => -lineSum W (route u),fun u z edge => ?_⟩
  obtain ⟨p,w,eq⟩ := (root u).reverse symm skew
  rw [base_same symm edge] at w
  have h := even _ _ (.next edge ((root z).join w))
  rw [line_cons,line_join,eq] at h
  rw [show W u z - (-lineSum W (route z) - -lineSum W (route u)) =
    W u z + (lineSum W (route z) + -lineSum W (route u)) by omega]
  exact h

theorem Travel.odd_simple {a : V} {es : List (V × V)} (h : Travel R a a es) (pos : ¬ 2 ∣ lineSum W es) :
    ∃ b ts, Travel R b b ts ∧ (ts.map Prod.fst).Nodup ∧ ¬ 2 ∣ lineSum W ts := by
  by_cases nd : (es.map Prod.fst).Nodup
  · exact ⟨_,_,h,nd,pos⟩
  obtain ⟨u,p,q,r,eq,s,y,l,n,m⟩ := h.split_repeat nd
  have sizes : es.length = p.length + q.length + r.length := by
    rw [eq,List.length_append,List.length_append]
  rw [eq,line_join,line_join] at pos
  by_cases hot : ¬ 2 ∣ lineSum W q
  · exact Travel.odd_simple y hot
  · exact Travel.odd_simple (s.join l) (by rw [line_join]; omega)
termination_by es.length
decreasing_by all_goals simp_all only [List.length_append] <;> omega


theorem Setup.odd_inner_loop (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) {p : Bool} (odd : ¬ 2 ∣ P.innerSum fs σ i p) :
    ∃ a es, Travel (P.innerStep fs σ i) a a es ∧ (es.map Prod.fst).Nodup ∧
      ¬ 2 ∣ lineSum (P.debt σ p) es := by
  apply byContradiction
  intro no
  have even : ∀ v es, Travel (P.innerStep fs σ i) v v es → 2 ∣ lineSum (P.debt σ p) es :=
    fun _ _ t => byContradiction fun n => no (t.odd_simple n)
  obtain ⟨ψ,eq⟩ := parity_potential (fun _ _ => P.step_back) (P.debt_skew σ p) even
  exact odd (P.inner_mod hs surface p ψ eq)

end Xinghan.Joint
