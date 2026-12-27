import ThirteenThin

/-!
# 一端缺一种取值，就少掉整整一半候选

坐标代表图上真实的自由双色连通分量。下面不需要知道该分量的长度。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}


def Panel.in_slice (P : Panel G v x l f c) (M : List (V → Color)) :=
  ∃ j β, ∀ σ, P.start σ ∈ M → σ j = β

def Panel.is_slice (P : Panel G v x l f c) (M : List (V → Color)) :=
  ∃ j β, ∀ σ, P.start σ ∈ M ↔ σ j = β

theorem Panel.missing (P : Panel G v x l f c) (sub : M ⊆ P.space)
    (miss : ¬ P.representedBy M) :
    ∃ u σ, ∀ d ∈ M, d u ≠ P.start σ u := by
  apply byContradiction
  intro no
  apply miss
  intro u k
  constructor
  · rintro ⟨σ,e⟩
    apply byContradiction
    exact fun fail => no ⟨u,σ,fun d m h => fail ⟨d,m,h.trans e⟩⟩
  rintro ⟨d,m,h⟩
  obtain ⟨σ,rfl⟩ := P.space_code (sub m)
  exact ⟨σ,h⟩

theorem Panel.lose_slice (P : Panel G v x l f c) (nd : M.Nodup) (sub : M ⊆ P.space)
    (pos : 0 < M.length) (miss : ¬ P.representedBy M) :
    ∃ j β, (∀ σ, P.start σ ∈ M → σ j = β) ∧
      (P.space.length = 2*M.length → ∀ σ, P.start σ ∈ M ↔ σ j = β) := by
  obtain ⟨u,σ,absent⟩ := P.missing sub miss
  have free : tag (cut G v).edge (lanePin x l) c u ≠ none := by
    intro t
    obtain ⟨d,k⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨τ,rfl⟩ := P.space_code (sub k)
    exact absent _ k (by simp [start,realize,t,BitFiber.read])
  obtain ⟨j,t⟩ := Option.ne_none_iff_exists'.mp free
  have half (τ) (m : P.start τ ∈ M) : τ j = !(σ j) :=
    Bool.eq_not_of_ne (mt (P.at_tag t τ σ).mpr (absent _ m))
  refine ⟨j,!(σ j),half,?_⟩
  intro equal τ
  refine ⟨half τ,?_⟩
  intro b
  obtain ⟨N,n,k,large,h⟩ := P.large_slice σ u
  have dis (a) (p : a ∈ M) (d) (q : d ∈ N) : a ≠ d := by
    rintro rfl
    exact absent _ p (h _ q)
  have uniq := List.nodup_append.mpr ⟨nd,n,dis⟩
  have mem : P.start τ ∈ M ++ N := by
    apply byContradiction
    intro no
    have ok : P.start τ :: (M ++ N) ⊆ P.space := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl|p
      · exact P.start_mem τ
      exact (List.mem_append.mp p).elim (fun m => sub m) (fun m => k m)
    have cap := (List.nodup_cons.mpr ⟨no,uniq⟩).length_le_of_subset ok
    rw [List.length_cons,List.length_append] at cap
    omega
  apply (List.mem_append.mp mem).resolve_right
  intro p
  have eq := (P.at_tag t τ σ).mp (h _ p)
  simp [eq] at b

theorem Panel.reverse_cap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (big : P.tilt Q) (pos : 0 < (Q.traffic P).length) :
    2 * (Q.traffic P).length ≤ min P.space.length Q.space.length ∧
    Q.in_slice (Q.traffic P) ∧ P.in_slice (Q.arrivals P) ∧
    (Q.space.length = 2*(Q.traffic P).length → Q.is_slice (Q.traffic P)) ∧
    (P.space.length = 2*(Q.traffic P).length → P.is_slice (Q.arrivals P)) := by
  obtain ⟨out',in'⟩ := P.thin_reverse Q rim big pos
  have n := Q.traffic_nd P
  have m := Q.arrivals_nd P
  have sub : Q.traffic P ⊆ Q.space := List.filter_sublist.subset
  have inc := Q.arrivals_sub P
  have len : (Q.arrivals P).length = (Q.traffic P).length := List.length_map _
  have q : ¬ Q.space.length < 2*(Q.traffic P).length :=
    fun lt => out' (Q.majority n sub lt)
  have p : ¬ P.space.length < 2*(Q.arrivals P).length :=
    fun lt => in' (P.majority m inc lt)
  obtain ⟨j,b,r,s⟩ := Q.lose_slice n sub pos out'
  obtain ⟨i,a,u,w⟩ := P.lose_slice m inc (by omega) in'
  exact ⟨by omega,⟨j,b,r⟩,⟨i,a,u⟩,fun e => ⟨j,b,s e⟩,fun e => ⟨i,a,w (by omega)⟩⟩

end Xinghan.Joint
