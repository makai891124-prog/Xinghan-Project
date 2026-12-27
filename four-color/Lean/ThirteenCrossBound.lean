import ThirteenCrossCut

/-! 从禁子式与三角形积分条件推出任意二分的跨组边上界。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

theorem three_neighbors {l : List V} (u : l.Nodup) (large : 2 < l.length) :
    ∃ a b c, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  match l with
  | [] | [_] | [_,_] => simp at large
  | a::b::c::t =>
    simp at u
    exact ⟨a,b,c,by simp,by simp,by simp,by grind only⟩

theorem too_many (pl : Planar G) (fill : triangular G) (sup : Supports G s)
    (xy : G.edge x y) (same : h x = h y)
    (u : l.Nodup) (m : ∀ a ∈ l, (band G h).edge x a ∧ (band G h).edge y a)
    (large : 2 < l.length) (ih : smaller V h s.length) : bound G h s := by
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := three_neighbors u large
  obtain ⟨⟨xa,da⟩,ya,_⟩ := m _ ma
  obtain ⟨⟨xb,db⟩,yb,_⟩ := m _ mb
  obtain ⟨⟨xc,dc⟩,yc,_⟩ := m _ mc
  have ax : a ≠ x ∧ a ≠ y := by grind only
  have bx : b ≠ x ∧ b ≠ y := by grind only
  have cx : c ≠ x ∧ c ≠ y := by grind only
  have ma' := (sup.2 _ _ xa).2
  have mb' := (sup.2 _ _ xb).2
  have mc' := (sup.2 _ _ xc).2
  apply Classical.byContradiction
  intro bad
  apply three_paths_forbidden pl xy xa xb xc ya yb yc ab ac bc
  · exact Classical.byContradiction (fun f => bad (cut_score pl fill sup xy xc yc same dc ma' mb'
      ⟨ax.1,ax.2,ac⟩ ⟨bx.1,bx.2,bc⟩ f ih))
  · exact Classical.byContradiction (fun f => bad (cut_score pl fill sup xy xa ya same da mb' mc'
      ⟨bx.1,bx.2,ab.symm⟩ ⟨cx.1,cx.2,ac.symm⟩ f ih))
  exact Classical.byContradiction (fun f => bad (cut_score pl fill sup xy xb yb same db ma' mc'
    ⟨ax.1,ax.2,ab⟩ ⟨cx.1,cx.2,bc.symm⟩ f ih))

theorem cross_step (pl : Planar G) (fill : triangular G) (sup : Supports G s)
    (n : 3 ≤ s.length) (ih : smaller V h s.length) : bound G h s := by
  by_cases eq : s.length = 3
  · exact three_budget _ _ eq
  by_cases e : ∃ x y, G.edge x y ∧ h x = h y
  · obtain ⟨x,y,xy,same⟩ := e
    have l := List.length_erase_of_mem (sup.2 _ _ xy).1
    let t := (s.erase x).erase y
    by_cases big : 2 < (overlap (band G h) x y t).length
    · exact too_many pl fill sup xy same (Euler.neighbors_nodup ((sup.1.erase x).erase y) x)
        (fun _ q => (Euler.mem_neighbors.mp q).2) big ih
    have m := ih _ _ (by omega : (s.erase x).length < s.length)
      (planarMinor pl (.contract xy)) (fill.shrink xy) (contracted_support sup xy) (by omega)
    have r := mass_shrink sup xy same
    unfold bound at *
    unfold t at big
    omega
  have bip : ∀ x y, G.edge x y → h x ≠ h y := fun x y f t => e ⟨x,y,f,t⟩
  have b := (fill.forest bip).edge_bound sup (by omega)
  have eq' : mass G h s = degreeSum G.edge s :=
    degreeSum_congr (G := band G h) (H := G)
      (fun i j _ _ => ⟨fun k => k.1,fun k => ⟨k,bip _ _ k⟩⟩)
  unfold bound
  omega

/-- 任何两组的跨组边至多 2n−4 条，左边为双计数。 -/
theorem cross_bound (h : V → Bool) (pl : Planar G) (fill : triangular G)
    (sup : Supports G s) (large : 3 ≤ s.length) :
    mass G h s + 8 ≤ 4 * s.length := by
  suffices aux : ∀ n, s.length = n → bound G h s from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing G s with
  | ind n ih =>
    intro eq
    apply cross_step pl fill sup large
    intro J t lt p f w n'
    exact ih _ (show t.length < n by omega) p f w n' rfl

end Xinghan.Joint.Crossing
