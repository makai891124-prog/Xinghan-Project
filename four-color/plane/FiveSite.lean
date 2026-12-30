import MinimalNet

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V}

lemma gap_four (k : CriticalNet R S) {x : V} (sz : (friends R S x).card = 4) :
    ∃ a ∈ friends R S x, ∃ b ∈ friends R S x, a ≠ b ∧ ¬R a b := by
  have nx : x ∉ friends R S x :=
    fun e => k.simple.diff _ _ (friend_mem.mp e).2 rfl
  have size : (insert x (friends R S x)).card = 5 := by
    rw [Finset.card_insert_of_notMem nx,sz]
  obtain ⟨a,ha,b,hb,ne,gap⟩ := nonadjacent_five k.simple k.drawn size
  rcases Finset.mem_insert.mp ha with rfl|ha <;>
    rcases Finset.mem_insert.mp hb with rfl|hb
  · exact False.elim (ne rfl)
  · exact False.elim (gap (friend_mem.mp hb).2)
  · exact False.elim (gap (k.simple.back _ _ (friend_mem.mp ha).2))
  · exact ⟨a,ha,b,hb,ne,gap⟩

theorem at_least_five (k : CriticalNet R S) {x : V} (hx : x ∈ S) :
    5 ≤ (friends R S x).card := by
  have low := at_least_four k hx
  by_contra few
  have sz : (friends R S x).card = 4 := by omega
  obtain ⟨a,ha,b,hb,ne,gap⟩ := gap_four k sz
  obtain ⟨hh,hw,hk⟩ := two_reductions k.simple k.drawn k.names
    (friend_mem.mp ha).2 (friend_mem.mp hb).2 ne
  have can := k.smaller (Finset.erase_ssubset hx) hh hw hk
  exact k.failure (save_one k.simple k.names ha hb ne gap sz.le can)

theorem critical_five (k : CriticalNet R S) :
    ∃ x ∈ S, (friends R S x).card = 5 := by
  obtain ⟨x,hx,hd⟩ := low_vertex k.simple k.drawn k.names (net_nonempty k)
  exact ⟨x,hx,le_antisymm hd (at_least_five k hx)⟩

theorem critical_many (k : CriticalNet R S) : 12 ≤ S.card := by
  have n := plane_density k.simple k.drawn k.names (net_nonempty k)
    (by decide : 2 ≤ 5) (fun _ hx => at_least_five k hx)
  omega

theorem names_failure [Fintype D] (hp : G.PlanarBridgeless) (h : G.Plain)
    (bad : ¬G.FourColorable) :
    ∃ (R : Lands G → Lands G → Prop) (S : Finset (Lands G)), CriticalNet R S := by
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  have d := dual_drawing hp.planar h
  have cover : CoversNames (dualEdges G) Finset.univ :=
    fun _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  apply descend_net (dual_neighbours hp h) (use_drawing d) cover
  rintro ⟨f,hf⟩
  exact bad ⟨fun i => fourTag (f (landAt G i)),
    fun x e => (hf _ _ ⟨x,rfl,rfl⟩).symm (tag_injective e),
    fun x => congrArg (fourTag ∘ f) (drawing_face d x)⟩

end Xinghan.Plane
