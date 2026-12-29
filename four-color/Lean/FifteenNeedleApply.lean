import FifteenNeedleJoin

/-!
给定没有奇圈的居中表，只要实际面内的偏移边可从一条指定边传到其余所有偏移边，就能在这条边上放一个点，把其余标记局限在居中表中。定理陈述和标记函数的输入都不含合法着色。
-/
namespace Xinghan.Marked.Needle

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Ten (Face Edge)
open Meeting (Centered Symmetric Link Fits spin Side)

variable {S : Type} [DecidableEq S] {G : Graph S} {s : List S} {fs : List (Face S)}
  {v : S → S → Bool} {i j k a b : S} {x y : Edge S → P}

def lift (p q : S → Bool) (e : Edge S) :=
  encode (fun i => Meeting.sign (p i) (q i)) e + P.a

theorem adjusted {p q : S → Bool} (r : Eliminate.validFaces G fs) (t : Fits G v p q)
    (s : List S) : Proper (dual s fs) (lift p q) ∧ blank (middle s fs v) (lift p q) := by
  refine ⟨proper_map (· + P.a) (fun _ _ h => cancel_right h) (into_dual s r (Meeting.legal t)),?_⟩
  intro e h
  have w := (List.mem_filter.mp h).1
  obtain ⟨i,j,k,m,rfl⟩ := used e ((mem_dedup _ _).mp w)
  have b := (middle_key r (Meeting.symmetric_of_split t.1) s m).mp h
  have y := (Gauge.tri_edges r m).1
  have d := (Meeting.alike t.1 y).mp b
  have a := t.2 _ _ ⟨y,b⟩
  rw [lift,encode_key,d]
  generalize p j=z
  generalize q i=l at a ⊢
  generalize q j=o at a ⊢
  cases z <;> cases l <;> cases o <;> first | rfl | contradiction

def Signal {E : Type} [DecidableEq E] (W : List (Star E)) (M : List E) (x : E) :=
  pool (score W) M (start x) = 1 ∧
  score W (mark W M x) = 1 ∧ mark W M x x = .a ∧ onlyOn (x::M) (mark W M x)

theorem single (p : Supports G s) (r : Eliminate.validFaces G fs)
    (g : Gauge.exact_table G fs) (u : Symmetric G v) (m : Centered fs v)
    (z : Meeting.NoOdd G v) (t : CyclicFace fs i j k) (d : v i j=true)
    (l : ∀ a b, Side G v a b → Link fs v i j a b) :
    Signal (dual s fs) (middle s fs v) (key s i j) := by
  obtain ⟨a,b,h⟩ := (Meeting.criterion r g).mpr ⟨u,m,z⟩
  obtain ⟨h₁,h₂⟩ := adjusted r h s
  have w (e) (f : e ∈ key s i j :: middle s fs v) : e ∈ names (dual s fs) := by
    rcases List.mem_cons.mp f with rfl|q
    · exact seen s t
    exact (List.mem_filter.mp q).1
  have j₁ := pin_all p r u m ⟨(Gauge.tri_edges r t).1,d⟩ l
  have j₂ := no_center r u m s t d
  exact ⟨odd w j₁ h₁ h₂ j₂,solved w j₁ h₁ h₂ j₂⟩

end Xinghan.Marked.Needle
