import RimProbeRooted

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {A : V → Prop} {m : V → V}
variable {x a b c d i j : V}


variable [Fintype V]

def rootedAt (A : V → Prop) (m : V → V) := Finset.univ.filter (fun v => A (m v))

lemma roots_mem : j ∈ rootedAt A m ↔ A (m j) :=
  ⟨fun p => (Finset.mem_filter.mp p).2,fun v => Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩⟩

theorem all_roots (h : Drawn R) (A : V → Prop) (sub : ∀ i j, L i j → R j i) :
    ∃ m, RootedMap R L A m ∧ ∀ i j, A i → connect L i j → A (m j) := by
  let C := Finset.univ.filter (RootedMap R L A)
  have q : id ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,root_start h A L⟩
  obtain ⟨m,v,top⟩ := Finset.exists_max_image C (fun x => (rootedAt A x).card) ⟨id,q⟩
  have z := (Finset.mem_filter.mp v).2
  refine ⟨m,z,?_⟩
  intro a b r k
  induction k with
  | refl => rwa [z.fix _ r]
  | @tail i j _ e t =>
    by_contra bad
    let n := fuse (m j) (m i) ∘ m
    have w : n ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.extend t bad e (sub _ _ e)⟩
    have up : rootedAt A m ⊂ rootedAt A n := by
      constructor
      · intro x y
        have d := roots_mem.mp y
        have f : m x ≠ m j := fun g => bad (g ▸ d)
        apply roots_mem.mpr
        rwa [show n x = m x from ite_eq_right f]
      intro down
      have hit : A (n j) := by rwa [show n j = m i from fuse_here _ _]
      exact bad (roots_mem.mp (down (roots_mem.mpr hit)))
    exact (not_le.mpr (Finset.card_lt_card up)) (top n w)

def levelPath (R : V → V → Prop) (m : V → V) (i j : V) := R i j ∧ m i = m j

omit [Fintype V] in
lemma level_same (e : connect (levelPath R m) a b) : m a = m b := by
  induction e with
  | refl => rfl
  | tail _ h q => exact q.trans h.2

/-- Contract simultaneously, with one surviving name for each connected fibre. -/
theorem draw_fibres (hr : Neighbours R) (h : Drawn R)
    (r : ∀ i, connect (levelPath R m) (m i) i)
    (e : ∀ i, m (m i) = m i) : Drawn (quotientAdj R m) := by
  obtain ⟨n,p,q⟩ := all_roots h (fun i => m i = i) (L:=levelPath R m)
    (fun _ _ d => hr.back _ _ d.1)
  have f : n = m := by
    funext i
    have d : m (n i) = n i := q _ i (e i) (r i)
    exact d.symm.trans (level_same (p.path i))
  exact f ▸ p.drawn

end Frontier

end Xinghan.Plane
