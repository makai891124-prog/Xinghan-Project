import RimProbePairs

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

def anchors (t : Deca) (a : Hue) :=
  t 0 = a ∧ t 2 = a ∧ t 4 = a ∧ t 6 = a ∧ t 8 = a

def separatedOdds (t : Deca) (a : Hue) :=
  t 1 ≠ a ∧ t 3 ≠ a ∧ t 5 ≠ a ∧ t 7 ≠ a ∧ t 9 ≠ a

lemma first_distinct (a b c d e g : Hue) (s : c ≠ a) (k : c ≠ b) :
    FillTen (ten a b a c a d a e a g) := by
  obtain ⟨v,av,gv,cv⟩ := spare_of_three a g c
  obtain ⟨w,aw,ew,vw⟩ := spare_of_three a e v
  obtain ⟨x,ax,dx,wx⟩ := spare_of_three a d w
  obtain ⟨y,ay,cy,xy⟩ := spare_of_three a c x
  exact ⟨a,c,y,x,w,v,⟨s,s,k,s⟩,⟨ay.symm,ay.symm,cy.symm,ay.symm⟩,
    ⟨ax.symm,ax.symm,dx.symm,ax.symm⟩,⟨aw.symm,aw.symm,ew.symm,aw.symm⟩,
    ⟨av.symm,av.symm,gv.symm,av.symm⟩,cy,xy.symm,wx.symm,vw.symm,cv.symm⟩

lemma Stalled.nearby (q : Stalled t) {a : Hue} (b : anchors t a) (d : t 3 ≠ a) :
    t 1 = t 3 := by
  obtain ⟨r,s,k,g,m⟩ := b
  have y : t = ten a (t 1) a (t 3) a (t 5) a (t 7) a (t 9) :=
    ten_ext r rfl s rfl k rfl g rfl m rfl
  by_contra n
  exact (q.change_ten y).obstruction (first_distinct _ _ _ _ _ _ d (Ne.symm n))

lemma next_anchor {a : Hue} (v : anchors t a) : anchors (t ∘ turnTwo) a :=
  ⟨v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,v.1⟩

theorem Stalled.same_odds (q : Stalled t) {a : Hue}
    (b : anchors t a) (d : separatedOdds t a) :
    t 1 = t 3 ∧ t 3 = t 5 ∧ t 5 = t 7 ∧ t 7 = t 9 :=
  ⟨q.nearby b d.2.1,q.turn.nearby (next_anchor b) d.2.2.1,
   q.turn.turn.nearby (next_anchor (next_anchor b)) d.2.2.2.1,
   q.turn.turn.turn.nearby (next_anchor (next_anchor (next_anchor b))) d.2.2.2.2⟩

end Frontier

end Xinghan.Plane
