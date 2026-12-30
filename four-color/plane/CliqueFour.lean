import Gather

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S K U : Finset V} {x : V}

lemma attach_all (z : CriticalNet R S) (hc : CompleteWithin R K) (sub : K ⊆ S)
    (hx : x ∈ S) (nx : x ∉ K) (xu : x ∈ U) (outside : U ⊆ S \ K)
    (exit : ∀ i ∈ U, ∀ j, j ∉ U → R i j → j ∈ K) :
    ∀ y ∈ K, ∃ i ∈ U, R i y := by
  intro y hy
  by_contra miss
  have yu : y ∉ U := fun e => (Finset.mem_sdiff.mp (outside e)).2 hy
  refine clique_barrier z hx (sub hy) xu yu (K:=K.erase y) ?_ ?_ (Finset.notMem_erase _ _) ?_
  · exact fun _ hi _ hj => hc _ (Finset.mem_erase.mp hi).2 _ (Finset.mem_erase.mp hj).2
  · exact fun e => nx (Finset.mem_erase.mp e).2
  · intro i hi j hj e
    refine Finset.mem_erase.mpr ⟨?_,exit i hi j hj e⟩
    intro t
    subst j
    exact miss ⟨i,hi,e⟩

/-- Four mutually adjacent vertices in a critical graph would either
    have a smaller separating clique, or contract to K5. -/
theorem no_clique_four (z : CriticalNet R S) (sub : K ⊆ S)
    (four : K.card = 4) (hc : CompleteWithin R K) : False := by
  have many := critical_many z
  obtain ⟨x,hx,nx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show K.card < S.card by omega)
  obtain ⟨U,xu,ou,draw,exit⟩ := gather_component z.simple z.drawn z.names hx nx
  have touch := attach_all z hc sub hx nx xu ou exit
  have away (j : V) (hj : j ∈ K) : gather x U j = j :=
    away_gather _ _ (fun t => (Finset.mem_sdiff.mp (ou t)).2 hj)
  have across (j : V) (hj : j ∈ K) : quotientAdj R (gather x U) x j := by
    obtain ⟨i,hi,e⟩ := touch _ hj
    exact ⟨fun t => nx (t.symm ▸ hj),i,j,e,here_gather _ _ hi,away _ hj⟩
  have five : (insert x K).card = 5 := by rw [Finset.card_insert_of_notMem nx,four]
  have und := quotient_undirected z.simple (gather x U)
  obtain ⟨a,ha,b,hb,ne,gap⟩ := nonadjacent_five und draw five
  rcases Finset.mem_insert.mp ha with rfl|ina <;>
    rcases Finset.mem_insert.mp hb with rfl|hb
  · exact ne rfl
  · exact gap (across _ hb)
  · exact gap (und.back _ _ (across _ ina))
  · exact gap ⟨ne,a,b,hc _ ina _ hb ne,away _ ina,away _ hb⟩

theorem no_fan_triangle (z : CriticalNet R S) (hx : x ∈ S)
    (near : K ⊆ friends R S x) (three : K.card = 3)
    (hc : CompleteWithin R K) : False := by
  have nx : x ∉ K := fun e => z.simple.diff _ _ (friend_mem.mp (near e)).2 rfl
  have sub : insert x K ⊆ S := Finset.insert_subset hx
    (fun _ hi => (friend_mem.mp (near hi)).1)
  apply no_clique_four z sub (by rw [Finset.card_insert_of_notMem nx,three])
  intro i hi j hj ne
  rcases Finset.mem_insert.mp hi with rfl|ini <;>
    rcases Finset.mem_insert.mp hj with rfl|hj
  · exact False.elim (ne rfl)
  · exact (friend_mem.mp (near hj)).2
  · exact z.simple.back _ _ (friend_mem.mp (near ini)).2
  · exact hc _ ini _ hj ne

end Xinghan.Plane
