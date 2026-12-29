import Orbits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D T : Type} (G : Hypermap D)


/-- Three local state updates. Only their triangular identity is assumed. -/
structure Moves (T : Type) where
  e : D → T → T
  n : D → T → T
  f : D → T → T
  triangle : ∀ x t, n (G.face (G.edge x)) (f (G.edge x) (e x t)) = t

namespace Moves
variable {G} (m : Moves G T)

def cover : Hypermap (D × T) where
  edge := stepMap G.edge m.e
  node := stepMap G.node m.n
  face := stepMap G.face m.f
  edgeK := fun x => Prod.ext (G.edgeK x.1) (m.triangle x.1 x.2)

structure Flat : Prop where
  edge : Returns G.edge m.e
  node : Returns G.node m.n
  face : Returns G.face m.f

structure Parallel (s : D → T) : Prop where
  edge : ∀ x, s (G.edge x) = m.e x (s x)
  node : ∀ x, s (G.node x) = m.n x (s x)
  face : ∀ x, s (G.face x) = m.f x (s x)

theorem liftStep (x y : D) (h : G.glink x y) (t : T) :
    ∃ u, m.cover.glink (x,t) (y,u) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨m.e x t,m.cover.glinkE _⟩
  · exact ⟨m.n x t,m.cover.glinkN _⟩
  · exact ⟨m.f x t,m.cover.glinkF _⟩

variable [Fintype D] [Fintype T]

theorem many (hp : G.Planar) (h : m.Flat) :
    nComp G.glink Set.univ * Fintype.card T ≤ nComp m.cover.glink Set.univ := by
  have he := more_orbits G.edgeI m.cover.edgeI h.edge
  have hn := more_orbits G.nodeI m.cover.nodeI h.node
  have hf := more_orbits G.faceI m.cover.faceI h.face
  have h1 : G.eulerRhs * Fintype.card T ≤ m.cover.eulerRhs := by
    unfold eulerRhs
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add he (Nat.add_le_add hn hf)
  have hg := G.evenGenus
  have hc := m.cover.evenGenus
  unfold EvenGenus at hg hc
  unfold Planar at hp
  rw [hp,Nat.mul_zero,zero_add] at hg
  rw [← hg] at h1
  unfold eulerLhs at h1 hc
  rw [Fintype.card_prod] at hc
  rw [Nat.add_mul,Nat.mul_assoc] at h1
  omega

/-- Every closed walk, including walks with repetitions, returns the state. -/
theorem no_drift (hp : G.Planar) (h : m.Flat) (x : D) (a b : T)
    (path : m.cover.gcomp (x,a) (x,b)) : a = b :=
  separate G.glinkC m.cover.glinkC m.liftStep (m.many hp h) x a b path

/-- The local choices glue over all components at once. -/
theorem integrate [Nonempty T] (hp : G.Planar) (h : m.Flat) :
    ∃ s : D → T, m.Parallel s := by
  obtain ⟨s,hs⟩ := next_state G.glinkC m.cover.glinkC m.liftStep (m.many hp h)
  exact ⟨s,fun x => (hs x _ _ (G.glinkE x) (m.cover.glinkE (x,s x))).symm,
    fun x => (hs x _ _ (G.glinkN x) (m.cover.glinkN (x,s x))).symm,
    fun x => (hs x _ _ (G.glinkF x) (m.cover.glinkF (x,s x))).symm⟩

/-- An observer may choose any state at the starting dart. Every destination
    in the component then carries one well-defined state, independent of path. -/
theorem destination (hp : G.Planar) (h : m.Flat) {x y : D} (a : T) (hy : G.gcomp x y) :
    ∃! b : T, m.cover.gcomp (x,a) (y,b) := by
  obtain ⟨v,hv⟩ := lift_path m.liftStep hy a
  refine ⟨v,hv,?_⟩
  intro b hb
  exact m.no_drift hp h y b v (connect_trans (m.cover.glinkC _ _ hb) hv)

end Moves

end Xinghan.Plane
