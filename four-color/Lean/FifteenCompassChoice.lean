import FifteenCompassForest

/-!
观测彼此相容以后再发问。若有连路，所有相容标定都给同一个相对号。若无连路，两个方向均能延伸。无解时必有负回路见证。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {A : S → S → Prop} {x y : Bool}

def Possible (A : S → S → Prop) (w : S → S → Bool) (a b : S) (x : Bool) :=
  ∃ f, Solves A w f ∧ (f a ^^ f b) = x

theorem vary (t : Solves A w f) (m : ∀ i j, A i j → d i = d j) :
    Solves A w (fun i => f i ^^ d i) := by
  intro i j e
  dsimp only
  rw [m i j e,← t _ _ e]
  simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_self,Bool.false_xor]

theorem two_futures (g : BothWays A) (t : Solves A w f) (m : ¬ Reach A w a b) (x : Bool) :
    Possible A w a b x := by
  classical
  let d := fun i => if Reach A w i b then f a ^^ f b ^^ x else false
  have k : ∀ i j, A i j → d i = d j := by
    intro i j e
    dsimp only [d]
    rw [reach_id g (w := w) e]
  refine ⟨_,vary t k,?_⟩
  have e : Reach A w b b := ⟨false,.stay _⟩
  dsimp only [d]
  rw [ite_eq_right m,ite_eq_left e,Bool.xor_false]
  simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_self,Bool.false_xor,Bool.xor_false]

theorem one_future (g : BothWays A) (h : Alt w) (q : Stable A w)
    (k : Route A w a b y) : Possible A w a b x ↔ x = y := by
  constructor
  · rintro ⟨_,t,z⟩
    exact z.symm.trans (forced t k)
  rintro rfl
  exact ⟨_,global_choice g h q,forced (global_choice g h q) k⟩

theorem ambiguous (g : BothWays A) (h : Alt w) (q : Stable A w) :
    (∀ x, Possible A w a b x) ↔ ¬ Reach A w a b := by
  constructor
  · rintro v ⟨y,k⟩
    have p := (one_future g h q k).mp (v (!y))
    cases y <;> contradiction
  exact two_futures g (global_choice g h q)

theorem clash (g : BothWays A) (h : Alt w) :
    (¬ ∃ f, Solves A w f) ↔ ∃ a, Route A w a a true := by
  rw [feasible g h,Stable]
  constructor
  · intro k
    apply Classical.byContradiction
    intro t
    exact k fun a x p => by cases x; rfl; exact (t ⟨a,p⟩).elim
  rintro ⟨a,m⟩ t
  exact Bool.noConfusion (t _ _ m)

end Xinghan.Marked.Compass
