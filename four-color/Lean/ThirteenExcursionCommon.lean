import ThirteenExcursionMissing

/-! 连通且补集连通的区域，与非分离无弦圈的交集仍相连。 -/

namespace Xinghan.Joint.Excursion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse
open Xinghan.Joint.Crossing (arm)

variable {K M R : V → Prop} {m n : V}

structure connectedPart (G : Graph V) (s : List V) (K : V → Prop) : Prop where
  across : ∀ i j, K i → K j → Walk G.edge K i j
  connected : ∀ i j, i ∈ s → j ∈ s → ¬K i → ¬K j → Walk G.edge (fun z => ¬K z) i j

theorem other_ring (l : peripheral G s E) : connectedPart G s (along E) :=
  ⟨fun _ _ => same_circle l.tocircuit,l.connected⟩

theorem no_gap (u : Supports G s) (pl : Planar G)
    (h : peripheral G s D) (l : connectedPart G s K)
    (m : common D K a) (n : common D K b)
    (k : ¬Walk G.edge (common D K) a b)
    (f : bridge G S x a b) (g : ∀ i, S i → K i ∧ ¬along D i) : False := by
  obtain ⟨F,r,p,w,_⟩ := rebase h m.1
  obtain ⟨A,B,rfl,y,z,_⟩ := p.split_at ((w b).mpr n.1)
  obtain ⟨i,v₁,v₂⟩ := route_missing y (fun j t => (w j).mp (along_add.mpr (.inl t))) n k
  obtain ⟨j,w₁,w₂⟩ := route_missing z (fun j t => (w j).mp (along_add.mpr (.inr t))) m
    (fun t => k (reverse_walk t))
  have e := located u p (show i ∈ nodes (A ++ B) by rw [nodes_add]; exact List.mem_append_left _ v₁)
  have d := located u p (show j ∈ nodes (A ++ B) by rw [nodes_add]; exact List.mem_append_right _ w₁)
  have path := l.connected i j e d v₂ w₂
  have o (i) (t : S i) := fun a₀ => (g _ t).2 ((w i).mp a₀)
  exact cannot_cross u pl r y z f o (fun i t =>
    ⟨by rintro rfl; exact t m.2,by rintro rfl; exact t n.2,fun b => t (g _ b).1⟩) v₁ w₁ path

theorem intersection (u : Supports G s) (pl : Planar G)
    (h : peripheral G s D) (l : connectedPart G s K)
    (m : common D K a) (n : common D K b) : Walk G.edge (common D K) a b := by
  let T := Walk G.edge (common D K) a
  have bad : blocked G K (along D) T := by
    intro i j _ _ p q r w e
    exact w (p.step (.inl e) ⟨r,q⟩)
  apply Classical.byContradiction
  intro k
  have o := goes_outside bad (l.across _ _ m.2 n.2) m.1 (.start m) n.1 k
  obtain ⟨i,j,x,S,f,g,p,q,r,z,t,y⟩ := o.take
  exact no_gap u pl h l ⟨g,f⟩ ⟨r,q⟩ (fun w => z (p.append w)) t y

end Xinghan.Joint.Excursion
