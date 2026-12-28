import FifteenContactEdge

/-!
三边接合的显式规则。两个余量相加，与 3 比较。
临界处还要排除两边恰被钉在同一个非零值。
-/

namespace Xinghan.Marked.Contact

def mix (f g : P → Prop) := (∃ p, f p) ∧ (∃ p, g p) ∧ ∀ p, f p ∨ g p

theorem avoid_nonempty {R : Signal} {i : Int} {p : P} (u : Can R i p) :
    ∃ v, Avoid R i v :=
  ⟨_,p,u,Ne.symm (different p)⟩

theorem mix_iff {R S : Signal} {i j : Int} :
    mix (Avoid R i) (Avoid S j) ↔
    ∃ p q, Can R i p ∧ Can S j q ∧ p ≠ q := by
  constructor
  · rintro ⟨⟨_,p,u,_⟩,⟨_,q,v,_⟩,t⟩
    by_cases e : p = q
    · subst q
      rcases t p with ⟨w,r,k⟩|⟨w,r,k⟩
      · exact ⟨w,p,r,v,k⟩
      exact ⟨p,w,u,r,Ne.symm k⟩
    exact ⟨p,q,u,v,e⟩
  rintro ⟨p,q,u,v,e⟩
  refine ⟨avoid_nonempty u,avoid_nonempty v,?_⟩
  intro w
  by_cases k : p = w
  · subst w
    exact Or.inr ⟨q,v,Ne.symm e⟩
  exact Or.inl ⟨p,u,k⟩

def fit (x y : View) := x.base ∧ y.high ∨ mix x.first y.second ∨
  mix x.second y.first ∨ x.high ∧ y.base

theorem fit_iff {R S : Signal} (h : Law R) (g : Law S) :
    Vertex R S ↔ fit (view R) (view S) := by
  simp only [fit,view,mix_iff]
  constructor
  · rintro ⟨k,p,q,u,v,d⟩
    have := ceiling h u
    have := ceiling g v
    have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases e with rfl|rfl|rfl|rfl
    · have eq := floorTest g v
      subst q
      exact .inl ⟨⟨p,u,d⟩,v⟩
    · exact .inr (.inl ⟨p,q,u,v,d⟩)
    · exact .inr (.inr (.inl ⟨p,q,u,v,d⟩))
    have eq := floorTest h u
    subst p
    exact .inr (.inr (.inr ⟨u,q,v,Ne.symm d⟩))
  rintro (⟨⟨p,u,w⟩,v⟩|⟨p,q,u,v,w⟩|⟨p,q,u,v,w⟩|⟨u,q,v,w⟩)
  · exact ⟨0,p,.z,u,v,w⟩
  · exact ⟨1,p,q,u,v,w⟩
  · exact ⟨2,p,q,u,v,w⟩
  exact ⟨3,.z,q,u,v,Ne.symm w⟩

def level : Kind → Int
  | .silent => -1
  | .zero => 0
  | .one _ => 1
  | .two _ => 2
  | .three => 3

def pinned : Kind → Option P
  | .one c | .two c => c
  | _ => none

def separate (l r : Option P) := ∀ p, l ≠ some p ∨ r ≠ some p

def works (c d : Kind) :=
  3 < level c + level d ∨
  level c + level d = 3 ∧ separate (pinned c) (pinned d)

theorem rule (c d : Kind) : fit (behavior c) (behavior d) ↔ works c d := by
  have alt (l : Option P) : ∃ p, l ≠ some p := real_line l
  cases c <;> cases d <;> simp [fit,behavior,mix,works,level,pinned,separate,varies,alt]

theorem vertex_sum {R S : Signal} (h : Law R) (g : Law S) :
    Vertex R S ↔ works (kind R) (kind S) := by
  rw [fit_iff h g,total h,total g,rule]

end Xinghan.Marked.Contact
