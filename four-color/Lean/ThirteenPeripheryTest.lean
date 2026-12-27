import ThirteenPeripherySum

/-! 指定避开一个顶点后，无弦且删后余部连通的圈足以检验所有闭走。此处尚未假设平面性。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

structure peripheral (G : Graph V) (s : List V) (D : List (Edge V)) : Prop
    extends circuit G D where
  outside : ∃ x, x ∈ s ∧ x ∉ nodes D
  connected : ∀ i j, i ∈ s → j ∈ s → i ∉ nodes D → j ∉ nodes D →
    Walk G.edge (fun k => k ∉ nodes D) i j

theorem lastRegion.ring (t : lastRegion G s x P S)
    (u : Supports G s) (r : resilient G s) (p : additive P)
    (h : shortest G P S a D) : peripheral G s D := by
  have walks (i : V) (k : i ∈ s) (l : i ∉ nodes D) :
      Walk G.edge (fun j => j ∉ nodes D) x i := by
    have z : S i := Classical.byContradiction fun n =>
      t.shallow u r p k ⟨n,fun f => l (t.must h f)⟩
    exact Fixed.stay_inside (t.visits i z) fun j w b => h.off j b w.ends
  refine ⟨h.circuit p,⟨x,t.inside x t.root,fun m => h.off _ m t.root⟩,?_⟩
  intro i j c d y z
  exact (reverse_walk (walks i c y)).append (walks j d z)

theorem test_at (u : Supports G s) (r : resilient G s) (m : x ∈ s) (p : additive P)
    (test : ∀ D, peripheral G s D → x ∉ nodes D → P D) :
    works G P (fun i => i = x) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨S,t⟩ := maximize u (start_region G m) h
  obtain ⟨a,D,k⟩ := t.first
  exact k.bad (test D (t.ring u r p k) (fun l => k.off _ l t.root))

end Xinghan.Joint.Periphery
