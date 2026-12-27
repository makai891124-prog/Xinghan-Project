import ThirteenStarTime

/-! 两个方向上的四个实际邻点。在同批每一行都能读出同一对相反反应。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

theorem StarRun.earlier (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.site fs u) (m : CyclicFace fs u a b)
    (ad : (P.frame a).ad) (aa : (t.front a).now.la) (n : t.slope u a = 4)
    (η : Bits G v x l c') : P.history (t.ι η) a 1 = D := by
  obtain ⟨ua,ab,bu⟩ := edges_of_cyclic surf m
  have r := t.right_of_a surf len p m ad aa n
  have ra : (Q.frame a).rootA := by
    rcases t.from_a p ((cut G v).symm ua) aa with e|e|e
    · exact e.2
    all_goals omega
  have ma := (P.finite.2 _ _ ab).1
  have mb := (P.finite.2 _ _ ab).2
  have wa := P.row_readout Q t.bad t.go t.cut_pair (P.adjacent_row t.out p.1.1 ua) ma η
  have wb := P.row_readout Q t.bad t.go t.cut_pair
    (P.adjacent_row t.out p.1.1 ((cut G v).symm bu)) mb η
  have live := P.all_live_of_bad t.bad (t.ι η)
  exact ViewPair.aa_read wa wb aa ra r (P.open_time live ma).arc (P.open_time live mb).arc
    (P.hist_ne live ab)

theorem StarRun.later (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.site fs u) (m : CyclicFace fs u a b)
    (ad : (P.frame b).ad) (dd : (t.front b).now.ld) (n : t.slope u b = -2)
    (η : Bits G v x l c') : P.history (t.ι η) b 7 = B := by
  obtain ⟨ua,ab,bu⟩ := edges_of_cyclic surf m
  have r := t.left_of_d surf len p m ad dd n
  have ra : (Q.frame b).rootA := by
    rcases t.from_d p bu dd with e|e|e
    · exact e.2
    all_goals omega
  have ma := (P.finite.2 _ _ ab).1
  have mb := (P.finite.2 _ _ ab).2
  have wa := P.row_readout Q t.bad t.go t.cut_pair (P.adjacent_row t.out p.1.1 ua) ma η
  have wb := P.row_readout Q t.bad t.go t.cut_pair
    (P.adjacent_row t.out p.1.1 ((cut G v).symm bu)) mb η
  have live := Q.all_live_of_bad t.bad η
  have w := ViewPair.da_read wa wb dd ra r (Q.open_time live ma).arc (Q.open_time live mb).arc
    (Q.hist_ne live ab)
  have join := P.join_word (σ := t.ι η) (η := η) Q (t.go.1 η) b
  simp only [tape10,linked5,prefix5,List.cons_append,List.nil_append,List.cons.injEq] at join
  grind only

theorem StarRun.before_c (p : t.site fs u) (aa : (t.front a).now.la)
    (n : t.place u a 2) (η : Bits G v x l c') : P.history (t.ι η) a 1 = A := by
  obtain ⟨ea,_,k⟩ := n
  have ra : (Q.frame a).lc := by
    rcases t.from_a p ea aa with e|e|e
    · omega
    · exact e.2
    omega
  have ma := (P.finite.2 _ _ ea).1
  have wa := P.row_readout Q t.bad t.go t.cut_pair
    (P.adjacent_row t.out p.1.1 ((cut G v).symm ea)) ma η
  have arc := (P.open_time (P.all_live_of_bad t.bad (t.ι η)) ma).arc
  have r := arc.forced.2.2.1 (wa.1 aa).1 (wa.2.2.2.2.1 ra).1
  simp only [prefix5,List.cons.injEq] at r
  exact r.2.1

theorem StarRun.after_b (p : t.site fs u) (dd : (t.front a).now.ld)
    (n : t.place u a 0) (η : Bits G v x l c') : P.history (t.ι η) a 7 = A := by
  obtain ⟨ea,_,k⟩ := n
  have ra : (Q.frame a).lb := by
    rcases t.from_d p ea dd with e|e|e
    · omega
    · exact e.2
    omega
  have ma := (P.finite.2 _ _ ea).1
  have wa := P.row_readout Q t.bad t.go t.cut_pair
    (P.adjacent_row t.out p.1.1 ((cut G v).symm ea)) ma η
  have arc := (Q.open_time (Q.all_live_of_bad t.bad η) ma).arc
  have r := arc.forced.2.2.2.2.2.2.1 (wa.2.2.2.2.2.1 ra).2 (wa.2.1 dd).2.1
  have join := P.join_word (σ := t.ι η) (η := η) Q (t.go.1 η) a
  simp only [tape10,linked5,prefix5,List.cons_append,List.nil_append,List.cons.injEq] at join r
  grind only

end Xinghan.Joint
