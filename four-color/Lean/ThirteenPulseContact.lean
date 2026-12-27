import ThirteenStreamResult

/-! 单边控制时，正向截线在中心终止的充要条件。 -/

namespace Xinghan.Joint

open Classical
variable {x y z : ViewPair} {m n : Frame}

def ViewPair.atAC (x : ViewPair) := x.now.la ∧ x.mid.lc
def ViewPair.atDB (x : ViewPair) := x.now.ld ∧ x.mid.lb
def ViewPair.atAA (x : ViewPair) := x.now.la ∧ x.mid.rootA
def ViewPair.atDA (x : ViewPair) := x.now.ld ∧ x.mid.rootA
def ViewPair.atCB (x : ViewPair) := x.now.lc ∧ x.mid.lb
def ViewPair.atCC (x : ViewPair) := x.now.lc ∧ x.mid.lc
def ViewPair.atCA (x : ViewPair) := x.now.lc ∧ x.mid.rootA

theorem ViewPair.contact_blank (m : x.outside) (n : z.outside) (l : x.mid.link z.mid) (k : z.contact) :
    ¬ x.localMark z ∧ ¬ z.localMark x := by
  constructor
  · intro p
    have q := mark_out m n p
    simp only [outside,contact,Frame.good,Frame.la,Frame.ld,Frame.lc,Frame.root,Frame.ad,
      Frame.bc] at n k q
    grind only
  · intro p
    have q := mark_out n m p
    simp only [outside,contact,Frame.good,Frame.la,Frame.ld,Frame.lc,Frame.lb,Frame.rd,
      Frame.root,Frame.link,Frame.roam,Frame.ad,Frame.bc] at m n l k q
    grind only

theorem ViewPair.contact_delta (m : x.outside) (n : z.outside) (l : x.mid.link z.mid) (k : z.contact) :
    x.delta z = 0 ∧ z.delta x = 0 := by
  obtain ⟨p,q⟩ := contact_blank m n l k
  simp [delta_mark x z m n,delta_mark z x n m,unitOf,p,q]

theorem ViewPair.at_stop (h : x.patch y z) (k : z.contact) :
    x.localMark y ↔ x.atAC ∧ (y.atDA ∨ y.atCB) ∨ (x.atAA ∨ x.atCC) ∧ y.atDB := by
  constructor
  · intro p
    have g : x.mid.link z.mid := Frame.turn_link h.2.2.2.2.1.2.2.1
    have l : y.mid.link z.mid := h.2.2.2.2.1.2.1
    rcases continue_or_contact h p with f|f
    · exact False.elim (f.1.elim (contact_blank h.1 h.2.2.1 g k).1
        (contact_blank h.2.1 h.2.2.1 l k).2)
    exact f.2.1
  have ra {f : Frame} (l : f.rootA) : f.ra :=
    ⟨.inl ⟨l.1,fun q => l.2.2.2 ⟨l.1,q⟩⟩,l.2.1⟩
  rintro (⟨m,v|b⟩|⟨u|c,n⟩)
  · exact .inl (.inr (.inl ⟨.inr (.inl ⟨m.2,m.1⟩),.inr (.inr (.inr
      ⟨ra v.2,.inr v.1⟩))⟩))
  · exact .inr ⟨m,b⟩
  · exact .inl (.inr (.inr (.inr ⟨.inl ⟨u.1,ra u.2⟩,.inr n⟩)))
  · have d : x.restore.now.rd := .inr ⟨.inr c.1.1,.inr c.1.1,h.1.2.2.1⟩
    exact .inl (.inr (.inr (.inr ⟨.inr (.inr (.inr ⟨d,c.2⟩)),.inr n⟩)))

end Xinghan.Joint
