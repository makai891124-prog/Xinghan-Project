import FifteenMeetingReal

/-!
要从若干次直接观察推知所有原点位置，恰好需要每类偏移边至少一问。反向见证可单独翻动任一遗漏的类。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

variable {A B : OriginAtlas.Space G} {ask : S → S → Prop}

open Classical

noncomputable def only (G : Graph S) (v : S → S → Bool) (a b i j : S) :=
  v i j && decide (Band G v a b i j)

theorem pick (G : Graph S) (v : S → S → Bool) (a b : S) :
    Allowed G v (only G v a b) := by
  refine ⟨fun i j e => by simp [only,e.2],?_⟩
  intro i j k t e z r
  have eq : Band G v a b i j ↔ Band G v a b k t :=
    ⟨fun h => chain h r,fun h => chain h (sym r)⟩
  simp [only,e.2,z.2,eq]

theorem single (sG : Supports G s) (r : Eliminate.validFaces G fs)
    (g : Gauge.exact_table G fs) (h : Actual G v A) (a b : S) :
    ∃ B, Actual G v B ∧ ∀ i j (l : G.edge i j),
      (A i j l).pos ≠ (B i j l).pos ↔ v i j=true ∧ Band G v a b i j := by
  obtain ⟨B,t,m⟩ := (exact_shifts sG r g h).mp (pick G v a b)
  refine ⟨B,t,?_⟩
  intro i j l
  have z : changedAt A B i j l=true ↔ v i j=true ∧ Band G v a b i j := by
    rw [m,only,Bool.and_eq_true,decide_eq_true_eq]
  simpa [changedAt] using z

def EqualOn (A B : OriginAtlas.Space G) (ask : S → S → Prop) :=
  ∀ i j (e : G.edge i j), ask i j → (A i j e).pos = (B i j e).pos

def Hits (G : Graph S) (v : S → S → Bool) (ask : S → S → Prop) :=
  ∀ i j, Side G v i j → ∃ a b, Side G v a b ∧ ask a b ∧ Band G v i j a b

def Determines (v : S → S → Bool) (A : OriginAtlas.Space G) (ask : S → S → Prop) :=
  ∀ B, Actual G v B → EqualOn A B ask → EqualOn A B (fun _ _ => True)

theorem determine (sG : Supports G s) (l : Actual G v A) (m : Hits G v ask) :
    Determines v A ask := by
  intro B h z
  obtain ⟨p,q,t,rfl⟩ := recover sG l
  obtain ⟨f,r,u,rfl⟩ := recover sG h
  have d := all_changes t u
  intro i j e _
  have w : changes v p q f r i j = false := by
    cases x : v i j with
    | false => exact d.1 i j ⟨e,x⟩
    | true =>
      obtain ⟨a,b,y,g,c⟩ := m _ _ ⟨e,x⟩
      rw [d.2 i j a b ⟨e,x⟩ y c,← measured t u y.1,changedAt,z _ _ y.1 g]
      simp
  rw [← measured t u e,changedAt] at w
  simpa using w

theorem criterion_ask (sG : Supports G s) (r : Eliminate.validFaces G fs)
    (g : Gauge.exact_table G fs) (h : Actual G v A) :
    Determines v A ask ↔ Hits G v ask := by
  refine ⟨?_,determine sG h⟩
  intro m i j e
  obtain ⟨B,t,k⟩ := single sG r g h i j
  apply Classical.byContradiction
  intro l
  have y : EqualOn A B ask := by
    intro a b q d
    apply Classical.byContradiction
    intro z
    obtain ⟨x,w⟩ := (k a b q).mp z
    exact l ⟨a,b,⟨q,x⟩,d,w⟩
  exact (k _ _ e.1).mpr ⟨e.2,reflexive ..⟩ (m B t y _ _ e.1 trivial)

end Xinghan.Marked.Meeting
