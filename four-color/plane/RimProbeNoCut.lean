import RimProbeTriangleCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

lemma out_symmetric (hr : Neighbours R) (e : outOf R K v w) : outOf R K w v :=
  ⟨hr.back _ _ e.1,e.2.2,e.2.1⟩

lemma uncut_path (z : CriticalNet R S) (notCut : ¬separatedBy R S K)
    (r : v ∈ S) (s : w ∈ S) (a : v ∉ K) (b : w ∉ K) :
    connect (outOf R K) v w := by
  let U := S.filter (connect (outOf R K) v)
  have outside {t : V} (p : connect (outOf R K) v t) : t ∉ K := by
    induction p with
    | refl => exact a
    | tail _ e _ => exact e.2.2
  by_contra bad
  apply notCut
  refine ⟨U,?_,⟨v,Finset.mem_filter.mpr ⟨r,connect_refl _⟩⟩,?_,?_⟩
  · intro i h
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1,outside (Finset.mem_filter.mp h).2⟩
  · refine ⟨w,Finset.mem_sdiff.mpr ⟨s,?_⟩⟩
    exact mt Finset.mem_union.mp (not_or.mpr ⟨fun t => bad (Finset.mem_filter.mp t).2,b⟩)
  intro i h j g e
  by_contra n
  have k := (Finset.mem_filter.mp h).2
  exact g (Finset.mem_filter.mpr
    ⟨(z.names _ _ e).2,connect_trans k (connect_of_rel ⟨e,outside k,n⟩)⟩)

lemma outside_walk {K : Finset V} (k : x ∈ K)
    (a : v ∉ K) (p : connect (outOf R K) v w) :
    Kempe.Walk (outOf R {x}) (fun y => y ∉ K) v w := by
  have t {i : V} (d : i ∉ K) : i ∉ ({x} : Finset V) :=
    fun m => d ((Finset.mem_singleton.mp m).symm ▸ k)
  induction p with
  | refl => exact .start a
  | tail _ e ih =>
    exact ih.step (.inl ⟨e.1,t e.2.1,t e.2.2⟩) e.2.2

def Over (R : V → V → Prop) (x v w : V) (K : Finset V) :=
  Kempe.Walk (outOf R {x}) (fun y => y ∈ K) v w

end Frontier

end Xinghan.Plane
