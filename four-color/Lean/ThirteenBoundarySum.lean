import ThirteenBoundaryGate

/-! 对一个外部连通块更换代表点。若通量不为零，则能在某个中心读到两块。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

theorem region.reroot (p : region H J h a b) :
    region H J h a = region H J h b := by
  funext c
  exact propext ⟨fun m => p.symm.trans m, fun m => p.trans m⟩

theorem read_cyclic (surf : Surface G.edge Y fs) (p : CyclicFace fs a b c) :
    G.edge a b ∧ G.edge b c ∧ G.edge c a := by
  rcases p with h|h|h
  · exact surf.1 _ h
  · have z := surf.1 _ h
    exact ⟨z.2.2,z.1,z.2.1⟩
  have z := surf.1 _ h
  exact ⟨z.2.1,z.2.2,z.1⟩

theorem find_both (surf : Surface G.edge Y fs) (sub : ∀ u v, G.edge u v → H.edge u v)
    (n : flux (belt fs J M) (region H J h x) (region H J h y) ≠ 0) :
    ∃ a, M a ∧ both H J h x y a := by
  have f {i j} (q : flow (belt fs J M) i j ≠ 0) (l : region H J h x i)
      (r : region H J h y j) : ∃ a, M a ∧ both H J h x y a := by
    rcases net_mem q with p|p
    · obtain ⟨a,t,g,k,_⟩ := mem_belt.mp p
      obtain ⟨ai,_,ja⟩ := read_cyclic surf t
      exact ⟨a,k,both.of_edges g (sub _ _ ai) (sub _ _ (G.symm ja)) l r⟩
    obtain ⟨a,t,g,k,_⟩ := mem_belt.mp p
    obtain ⟨aj,_,ia⟩ := read_cyclic surf t
    exact ⟨a,k,both.of_edges g (sub _ _ (G.symm ia)) (sub _ _ aj) l r⟩
  rcases Int.lt_or_gt_of_ne n with r|r
  · obtain ⟨i,j,p,q,m⟩ := take_neg r
    exact f (Int.ne_of_lt m) p q
  obtain ⟨i,j,p,q,m⟩ := take_pos r
  exact f (Int.ne_of_gt m) p q

theorem twin_total (surf : Surface G.edge Y fs) (sub : ∀ u v, G.edge u v → H.edge u v)
    (n : a ≠ b)
    (at_most : ∀ c, both H J h x y c → a ≠ c → b = c) :
    flux (belt fs J (fun i => i ≠ a)) (region H J h x) (region H J h y) =
      flux (belt fs J (fun i => i = b)) (region H J h x) (region H J h y) := by
  have f₀ : flux (belt fs J (fun i => i ≠ a ∧ i ≠ b)) (region H J h x) (region H J h y) = 0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨c,⟨u,v⟩,g⟩ := find_both surf sub no
    exact v (at_most c g u.symm).symm
  have p := split_one fs J (fun i => i ≠ a) b (pairW H J h x y) n.symm
  unfold flux at *
  unfold pairW at p
  rw [p,f₀,Int.add_zero]

end Xinghan.Joint.Shore
