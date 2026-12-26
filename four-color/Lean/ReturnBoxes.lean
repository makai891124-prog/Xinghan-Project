import ReturnWalsh
import ThinSpectrum

/-!
# 从两次读数的相关和到初态立方体上的带符号容斥

任意有限谓词都能用补集的单点盒表示。这里只证明事件表存在。
这张表可能指数大，不提供快速算法，亦不承担实际图上轨迹的证明。
若另有由图结构给出的短表，ie_corr 可直接使用短表。
-/

namespace Xinghan.ReturnWalsh

open Classical
open Xinghan.Fixed (switchCube)
open Xinghan.SignCube (character total response)
open Xinghan.Clauses (Event Fires Avoids Irredundant)

variable {I : Type} {K L : List I}

def point (x : I → Bool) : Event I := fun i u => u = x i

theorem fires_point (x y : I → Bool) : Fires (point x) y ↔ y = x :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

noncomputable def boxes (K : List I) (p : (I → Bool) → Prop) : List (Event I) :=
  (Sieve.restrictTo (switchCube K) (fun y => ¬ p y)).map point

theorem avoids_boxes (all : ∀ i, i ∈ K) (p : (I → Bool) → Prop) (x : I → Bool) :
    Avoids (boxes K p) x ↔ p x := by
  constructor
  · intro h
    apply byContradiction
    intro bad
    have m : x ∈ Sieve.restrictTo (switchCube K) (fun y => ¬ p y) :=
      Clauses.mem_restrict.mpr ⟨Fixed.cube_total all x,bad⟩
    exact h _ (List.mem_map.mpr ⟨x,m,rfl⟩) ((fires_point _ _).mpr rfl)
  · intro good E m hit
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have eq := (fires_point _ _).mp hit
    exact (Clauses.mem_restrict.mp my).2 (eq ▸ good)

theorem table (all : ∀ i, i ∈ K) (p : (I → Bool) → Prop) :
    ∃ T : List (Event I), T.Nodup ∧ Irredundant T ∧ ∀ x, Avoids T x ↔ p x := by
  obtain ⟨T,_,nd,ir,eq⟩ := SignCube.thin_table (boxes K p)
  exact ⟨T,nd,ir,fun x => (eq x).trans (avoids_boxes all p x)⟩

/-- 每个方向上按终态的正负号分别筛选起点，取两张表的带符号容斥之差。 -/
theorem ie_boxes (nd : K.Nodup) (all : ∀ i, i ∈ K)
    (sub : L.Sublist K) {t : I → Bool} (mt : t ∈ switchCube L)
    (gate : (I → Bool) → Prop) (b : (I → Bool) → I → Bool) :
    ∃ P N : List (Event I),
      (∀ x, Avoids P x ↔ gate x ∧ character L t (b x) = 1) ∧
      (∀ x, Avoids N x ↔ gate x ∧ character L t (b x) = -1) ∧
      corr L (switchCube K) gate id b t = response K t P - response K t N := by
  obtain ⟨P,_,_,p⟩ := table all (fun x => gate x ∧ character L t (b x) = 1)
  obtain ⟨N,_,_,n⟩ := table all (fun x => gate x ∧ character L t (b x) = -1)
  exact ⟨P,N,p,n,ie_corr nd all sub mt gate b P N p n⟩

/-- 全方向的容斥差之和精确计数同时保向的有效起点。
    每个方向对应的两张表均可以任取，只要表示规定的两个谓词。 -/
theorem ie_diagonal (nd : K.Nodup) (all : ∀ i, i ∈ K)
    (sub : L.Sublist K) (gate : (I → Bool) → Prop) (b : (I → Bool) → I → Bool)
    (P N : (I → Bool) → List (Event I))
    (p : ∀ t ∈ switchCube L, ∀ x, Avoids (P t) x ↔ gate x ∧ character L t (b x) = 1)
    (n : ∀ t ∈ switchCube L, ∀ x, Avoids (N t) x ↔ gate x ∧ character L t (b x) = -1) :
    total L (fun t => response K t (P t) - response K t (N t)) =
      (2 : Int)^L.length *
        (Sieve.count (switchCube K) (fun x => gate x ∧ ∀ i ∈ L, x i = b x i) : Int) := by
  refine Eq.trans ?_ (diagonal (nd.sublist sub) (switchCube K) gate id b)
  apply SignCube.total_congr
  intro t m
  exact (ie_corr nd all sub m gate b _ _ (p t m) (n t m)).symm

end Xinghan.ReturnWalsh
