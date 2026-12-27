import ThirteenContinue
import ThirteenSealAll

/-! 三角面的环量严格限制在 0、+1、−1，非零时保留方向与顶点。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair}

theorem Frame.turn_link {a b : Frame} (g : a.link b) : b.link a := by
  simp only [link] at *
  grind only

theorem ViewPair.route_rotate (h : x.route y z) : y.route z x := by
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  have := h.2.2.2
  unfold Frame.mixed at *
  grind only

theorem ViewPair.route_turn (h : x.route y z) : y.route x z := by
  refine ⟨Frame.turn_link h.1,Frame.turn_link h.2.2.1,Frame.turn_link h.2.1,?_⟩
  have := h.2.2.2
  unfold Frame.mixed at *
  grind only

theorem ViewPair.traverse_rotate (h : x.traverse y z) : y.traverse z x :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem ViewPair.traverse_turn (h : x.traverse y z) : y.traverse x z := by
  simp only [traverse,leg,witness] at *
  grind only

theorem ViewPair.patch_rotate (h : x.patch y z) : y.patch z x := by
  obtain ⟨a,b,c,u,v,m,n⟩ := h
  exact ⟨b,c,a,route_rotate u,route_rotate v,traverse_rotate m,traverse_rotate n⟩

theorem ViewPair.patch_turn (h : x.patch y z) : y.patch x z := by
  obtain ⟨a,b,c,u,v,m,n⟩ := h
  exact ⟨b,a,c,route_turn u,route_turn v,traverse_turn m,traverse_turn n⟩

noncomputable def ViewPair.delta (x y : ViewPair) : Int :=
  x.restore.index y.restore + unitOf (x.correction y) - unitOf (y.correction x)

theorem ViewPair.delta_reverse (x y : ViewPair) : x.delta y = -y.delta x := by
  have := reverse_index x.restore y.restore
  unfold delta
  omega

theorem ViewPair.delta_mark (x y : ViewPair) (hx : x.outside) (hy : y.outside) :
    x.delta y = unitOf (x.localMark y) - unitOf (y.localMark x) := by
  have one (x y : ViewPair) (l : x.outside) (r : y.outside) : unitOf (x.restore.cross y.restore) + unitOf (x.correction y) =
      unitOf (x.localMark y) := by
    by_cases g : x.correction y
    · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := g
      have t : ¬x.restore.cross y.restore := by
        simp only [outside,Frame.good,Frame.bc,Frame.ad,Frame.la,Frame.lc,Frame.lb] at l r a b c d
        simp [restore,cross,leftBank,rightBank,east,west,north,south,swap,Frame.la,Frame.lb,
          Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.bc]
        grind only
      simp [unitOf,localMark,show x.correction y from ⟨⟨a,b⟩,c,d⟩,t]
    simp [unitOf,localMark,g]
  have := one x y hx hy
  have := one y x hy hx
  unfold delta index
  omega

def ViewPair.stop (x y z : ViewPair) :=
  x.endsAt y z ∨ y.endsAt z x ∨ z.endsAt x y

noncomputable def ViewPair.curl (x y z : ViewPair) : Int :=
  x.delta y + y.delta z + z.delta x

theorem ViewPair.curl_rotate (x y z : ViewPair) : x.curl y z = y.curl z x := by
  unfold curl
  omega

theorem ViewPair.curl_turn (x y z : ViewPair) : x.curl y z = -y.curl x z := by
  have := delta_reverse x y
  have := delta_reverse y z
  have := delta_reverse z x
  unfold curl
  omega

theorem ViewPair.curl_positive (h : x.patch y z) (m : x.localMark y) :
    x.curl y z = 0 ∨ x.curl y z = 1 ∧ x.endsAt y z := by
  rw [curl,delta_mark x y h.1 h.2.1,delta_mark y z h.2.1 h.2.2.1,delta_mark z x h.2.2.1 h.1]
  rcases continue_or_contact h m with ⟨t,both,n,l,r⟩ | t
  · left
    rcases t with u|u
    · have v : ¬z.localMark y := fun v => both ⟨u,v⟩
      simp [unitOf,m,n,l,r,u,v]
    · have v : ¬x.localMark z := fun v => both ⟨v,u⟩
      simp [unitOf,m,n,l,r,u,v]
  · refine .inr ⟨?_,t⟩
    obtain ⟨_,_,a,b,c,d,e⟩ := t
    simp [unitOf,m,a,b,c,d,e]

theorem ViewPair.patch_curl (h : x.patch y z) :
    x.curl y z = 0 ∨ x.curl y z = 1 ∧ x.stop y z ∨ x.curl y z = -1 ∧ y.stop x z := by
  have one {x y z : ViewPair} (g : x.patch y z)
      (m : x.localMark y ∨ y.localMark z ∨ z.localMark x) :
      x.curl y z = 0 ∨ x.curl y z = 1 ∧ x.stop y z := by
    rcases m with k|k|k
    · exact (curl_positive g k).imp_right (fun t => ⟨t.1,.inl t.2⟩)
    · rw [curl_rotate x y z]
      exact (curl_positive (patch_rotate g) k).imp_right (fun t => ⟨t.1,.inr (.inl t.2)⟩)
    · rw [curl_rotate x y z,curl_rotate y z x]
      exact (curl_positive (patch_rotate (patch_rotate g)) k).imp_right
        (fun t => ⟨t.1,.inr (.inr t.2)⟩)
  by_cases p : x.localMark y ∨ y.localMark z ∨ z.localMark x
  · exact (one h p).imp_right Or.inl
  by_cases n : y.localMark x ∨ x.localMark z ∨ z.localMark y
  · rw [curl_turn x y z]
    rcases one (patch_turn h) n with g|⟨g,w⟩
    · left; omega
    · exact .inr (.inr ⟨by omega,w⟩)
  left
  simp only [not_or] at p n
  simp [curl,delta_mark x y h.1 h.2.1,delta_mark y z h.2.1 h.2.2.1,delta_mark z x h.2.2.1 h.1,
    unitOf,p.1,p.2.1,p.2.2,n.1,n.2.1,n.2.2]

end Xinghan.Joint
