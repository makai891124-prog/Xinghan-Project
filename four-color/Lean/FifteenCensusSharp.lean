import FifteenCensusModulus

/-!
任意固定轮表的下界与可用真实单点提问的上界。每个完整轮次都保证见亮。各轮记录不需要按人关联。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def serves (P : List (List Border)) :=
  P.all fun l => decide (l.length=5) && (List.range 31).all fun i => !(dark l i)

def Real (P : List (List Border)) :=
  ∀ l∈P,l.length=5 ∧ Connected l ∧ Task.Single (Prior.halt l) ∧ Wins (Prior.halt l)

theorem real_check (u : serves P=true) : Real P := by
  intro l a
  have k := Bool.and_eq_true_iff.mp (List.all_eq_true.mp u _ a)
  have t : Detects l := by
    intro x b
    obtain ⟨i,v,f⟩ := reached x b
    have r := List.all_eq_true.mp k.2 i (List.mem_range.mpr v)
    apply Classical.byContradiction
    intro h
    have s : Silent (faceAt i) l := by
      intro e m
      rw [← f,← edge_read _ (displays b)]
      exact Bool.eq_false_iff.mpr (fun q => h ⟨e,m,q⟩)
    rw [dark_iff.mpr s] at r
    cases r
  have c := exact_hit.mp t
  exact ⟨of_decide_eq_true k.1,c,Mean.one_per_stop (Prior.all_one _),Prior.wins_halt c⟩

theorem real_eight : Real eight := real_check (by decide +kernel)
theorem real_nine : Real nine := real_check (by decide +kernel)

def Best (d : Nat) (P : List (List Border)) :=
  Real P ∧ Reads d P ∧ ∀ R,Reads d R → P.length≤R.length

theorem exact_eight : Best 0 eight :=
  ⟨real_eight,twice (certify first_ok),fun _ h => exact_lower h⟩

theorem odd_eight (a : 1<d) (b : d%2=1) : Best d eight :=
  ⟨real_eight,odd_case b,fun _ h => count_lower a h⟩

theorem even_nine (a : 0<d) (b : d%2=0) : Best d nine := by
  refine ⟨real_nine,unit (certify extra_ok) _,?_⟩
  intro R h
  have e : Reads (d/2*2) R := by rwa [show d/2*2=d by omega]
  exact nine_lower (reduce_mod (by omega : 0<d/2) e)

theorem trivial_one : Best 1 [] :=
  ⟨by simp [Real],fun _ _ _ _ _ => by omega,fun _ _ => Nat.zero_le _⟩

theorem simultaneous :
    Best 0 eight ∧ (∀ d,1<d → d%2=1 → Best d eight) ∧
      (∀ d,0<d → d%2=0 → Best d nine) ∧ Best 1 [] :=
  ⟨exact_eight,fun _ => odd_eight,fun _ => even_nine,trivial_one⟩

end Xinghan.Marked.Listen.Hear.Census
