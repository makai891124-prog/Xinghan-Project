import RimProbeSurround

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

lemma gather_avoids (hy : y ∈ K) (d : x ≠ y) (v : V) : gather x K v ≠ y := by
  by_cases t : v ∈ K
  · rwa [here_gather _ _ t]
  rw [away_gather _ _ t]
  exact fun e => t (e.symm ▸ hy)

lemma gather_different (p : JoinedCore R x K)
    (ind : ∀ i ∈ B, ∀ j ∈ B, ¬R i j) (hr : Neighbours R)
    (e : outOf R K v w) : gather x (K ∪ B) v ≠ gather x (K ∪ B) w := by
  intro eq
  have v1 := e.2.1
  have w1 := e.2.2
  by_cases a : v ∈ K ∪ B <;> by_cases b : w ∈ K ∪ B
  · exact ind v ((Finset.mem_union.mp a).resolve_left v1) w
      ((Finset.mem_union.mp b).resolve_left w1) e.1
  · rw [here_gather _ _ a,away_gather _ _ b] at eq
    exact w1 (eq ▸ p.root)
  · rw [away_gather _ _ a,here_gather _ _ b] at eq
    exact v1 (eq.symm ▸ p.root)
  · rw [away_gather _ _ a,away_gather _ _ b] at eq
    exact hr.diff _ _ e.1 eq

variable [Fintype V]

lemma JoinedCore.smaller (z : CriticalNet R S) (p : JoinedCore R x K)
    (hx : x ∈ S) (hy : y ∈ S) (t : y ∈ K) (r : x ≠ y) :
    ∃ f, Kempe.Proper (quotientAdj R (gather x K)) f := by
  have h : CoversNames (quotientAdj R (gather x K)) (S.erase y) := by
    intro i j e
    obtain ⟨a,b⟩ := gather_keep x hx z.names K _ _ e
    obtain ⟨_,v,w,_,rfl,rfl⟩ := e
    exact ⟨Finset.mem_erase.mpr ⟨gather_avoids t r v,a⟩,
      Finset.mem_erase.mpr ⟨gather_avoids t r w,b⟩⟩
  exact palette_iff.mp (z.smaller (Finset.erase_ssubset hy)
    (quotient_undirected z.simple _) (p.drawing z.simple z.drawn) h)

/-- From an arbitrary independent family touching the core to a single colour. -/
theorem outside_same (z : CriticalNet R S) (p : JoinedCore R x K)
    (e : R x y) (t : y ∈ K)
    (touch : ∀ i ∈ B, seesCore R K i) (ind : ∀ i ∈ B, ∀ j ∈ B, ¬R i j) :
    ∃ f : V → Hue, Kempe.Proper (outOf R K) f ∧ ∃ a, ∀ i ∈ B, f i = a := by
  obtain ⟨hx,hy⟩ := z.names x y e
  obtain ⟨f,g⟩ := (p.expand touch).smaller z hx hy
    (Finset.mem_union_left _ t) (z.simple.diff _ _ e)
  refine ⟨f ∘ gather x (K ∪ B),?_,f x,fun i a => congrArg f
    (here_gather _ _ (Finset.mem_union_right _ a))⟩
  intro i j h
  exact g ⟨gather_different p ind z.simple h,i,j,h.1,rfl,rfl⟩

end Frontier

end Xinghan.Plane
