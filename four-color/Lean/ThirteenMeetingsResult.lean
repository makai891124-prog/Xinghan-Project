import ThirteenMeetingsSent

/-! 三个余段若都能被另外两段绕过，收缩后会在同一张图上产生三条被禁止的路。 -/

namespace Xinghan.Joint.Meetings

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}


theorem at_most_two (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E) (r : peripheral G s F)
    (m : meeting D x y) (n : meeting E x y) (o : meeting F x y)
    (hl : along D ≠ along E) (hr : along D ≠ along F) (lr : along E ≠ along F) :
    False := by
  obtain ⟨a,p⟩ := part_rest h m
  obtain ⟨b,q⟩ := part_rest l n
  obtain ⟨c,t⟩ := part_rest r o
  have pq := parted u pl g h l hl m n
  have pt := parted u pl g h r hr m o
  have qt := parted u pl g l r lr n o
  obtain ⟨H,π,minor,map,k⟩ := pack (L₀ := row x y D E F a b c) u (by
    intro i v
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl
    · exact p.root
    · exact q.root
    exact t.root) (by simp [row,List.pairwise_cons,Collapse.apart,pq,pt,qt])
  have a₀ := p.root.1
  have b₀ := q.root.1
  have c₀ := t.root.1
  have ab : a ≠ b := fun e => pq _ a₀ (e.symm ▸ b₀)
  have ac : a ≠ c := fun e => pt _ a₀ (e.symm ▸ c₀)
  have bc : b ≠ c := fun e => qt _ b₀ (e.symm ▸ c₀)
  have A₁ : ∀ i, restOf D x y i → π i = a := k.in_set (a,restOf D x y) (by simp [row])
  have B₁ : ∀ i, restOf E x y i → π i = b := k.in_set (b,restOf E x y) (by simp [row])
  have C₁ : ∀ i, restOf F x y i → π i = c := k.in_set (c,restOf F x y) (by simp [row])
  obtain ⟨X,Y⟩ := fixed_ends k
  have xy := (share_edge h.tocircuit m).2.2
  have apart := fun i => secure (i := i) k a₀ b₀ c₀
  have images := fun i => outside_fibre (i := i) k ab ac bc a₀ b₀ c₀
  have a₁ := A₁ _ a₀
  have b₁ := B₁ _ b₀
  have c₁ := C₁ _ c₀
  have a₂ := located u h.closed.choose_spec a₀.1
  have b₂ := located u l.closed.choose_spec b₀.1
  have c₂ := located u r.closed.choose_spec c₀.1
  exact Crossing.three_paths_forbidden (planarMinor pl minor)
    (sent_edge map xy X Y (by rintro rfl; exact G.irr _ xy))
    (sent_port map p.left X A₁ a₀.2.1) (sent_port map q.left X B₁ b₀.2.1)
    (sent_port map t.left X C₁ c₀.2.1) (sent_port map p.right Y A₁ a₀.2.2)
    (sent_port map q.right Y B₁ b₀.2.2) (sent_port map t.right Y C₁ c₀.2.2)
    ab ac bc
    (sent_avoid map r o apart (fun i => (images i).2.2) a₁ b₁ a₂ b₂
      (part_off u pl g h r hr m o a₀) (part_off u pl g l r lr n o b₀))
    (sent_avoid map h m apart (fun i => (images i).1) b₁ c₁ b₂ c₂
      (part_off u pl g l h hl.symm n m b₀) (part_off u pl g r h hr.symm o m c₀))
    (sent_avoid map l n apart (fun i => (images i).2.1) a₁ c₁ a₂ c₂
      (part_off u pl g h l hl m n a₀) (part_off u pl g r l lr.symm o n c₀))

end Xinghan.Joint.Meetings
