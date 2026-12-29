import FifteenLastDot
import FifteenResiduePalette

/-!
不选根。权表的最大总次数与 3n 的差给出精确最低点数。本节只用各个坐标轴都来自实边，不假设可以任意加入两个常值因子。
-/
namespace Xinghan.Marked.Residue
open Q
variable {n : Nat}

abbrev Allowed (n : Nat) := (Points n → Q) → Prop

def basis (a : Allowed n) :=
  (∀ f, a f → Pay n 1 f) ∧ (∀ u : Powers n, wt u = 1 → a (nmul u))

def rawHit (l : Cloud n) (a : Allowed n) (m : Nat) :=
  ∃ s : List (Points n → Q), s.length=m ∧ (∀ f ∈ s, a f) ∧ sense l (readDots s)=1

theorem realise {a : Allowed n} (h : basis a) (p : Powers n) :
    ∃ s : List (Points n → Q), s.length=wt p ∧ (∀ f ∈ s, a f) ∧ readDots s=nmul p := by
  generalize r : wt p=m
  induction m generalizing p with
  | zero =>
    rcases split_powers p with ⟨_,e⟩|⟨u,v,_,q,_⟩
    · exact ⟨[],rfl,by simp,funext fun x => (e x).symm⟩
    omega
  | succ m ih =>
    rcases split_powers p with ⟨u,_⟩|⟨u,v,e,q,t⟩
    · omega
    obtain ⟨s,b,c,d⟩ := ih v (by omega)
    refine ⟨nmul u::s,by simp [b],?_,?_⟩
    · intro f p
      rcases List.mem_cons.mp p with rfl|p
      · exact h.2 _ e
      exact c f p
    funext x;rw [readDots,d,t]

variable {a : Allowed n} {k m : Nat} {l : Cloud n} {p : Powers n}

theorem raw_exact (h : basis a) (e : leading l k p 1) : rawHit l a k := by
  obtain ⟨s,r,c,t⟩ := realise h (fillThree p)
  have b := fill_size p (e.2.1 _ _ e.2.2.1).1
  have z := e.2.2.2.1
  exact ⟨s,by omega,c,by rw [t,top_read e]⟩

theorem raw_lower (h : basis a) (e : leading l k p 1) (hit : rawHit l a m) : k≤m := by
  obtain ⟨s,rfl,c,t⟩ := hit
  exact Nat.le_of_not_gt fun z => one_nz (t.symm.trans
    (pay_fewer e.2.1 (pay_inputs s (fun f i => h.1 f (c f i))) z))

/-- Every shorter homogeneous polynomial vanishes. This is the only
    consequence of the negative-degree vanishing needed here. -/
def graded (l : Cloud n) (a : Allowed n) (D : Int) :=
  ∀ j : Nat, (j:Int)<D → ¬rawHit l a j

theorem lower_degree {D} (h : basis a) (e : leading l k p 1) (g : graded l a D) :
    D≤(k:Int) := by
  have q : ¬(k:Int)<D := fun z => g k z (raw_exact h e)
  omega

def originHit (l : Cloud n) (a : Allowed n) (D : Int) :=
  ∃ j : Nat, (j:Int)=D ∧ rawHit l a j

theorem tight_iff {D} (h : basis a) (e : leading l k p 1) (g : graded l a D) :
    originHit l a D ↔ D=(k:Int) := by
  constructor
  · rintro ⟨j,r,z⟩
    have t := raw_lower h e z
    have u := lower_degree h e g
    omega
  exact fun q => ⟨k,q.symm,raw_exact h e⟩


def graded3 (l : Cloud n) (a : Allowed n) (D : Int) :=
  ∀ j : Nat, rawHit l a j → ∃ q : Nat, (j:Int)=D+3*q

theorem graded_gap {D} (h : basis a) (e : leading l k p 1) (g : graded3 l a D) :
    ∃ q : Nat, (k:Int)=D+3*q ∧ (originHit l a D ↔ q=0) := by
  obtain ⟨q,r⟩ := g _ (raw_exact h e)
  have f : graded l a D := by
    intro j low hit
    obtain ⟨_,_⟩ := g j hit
    omega
  refine ⟨q,r,?_⟩
  rw [tight_iff h e f];omega

theorem same_minimum {r j} {t : Cloud r} {b : Allowed r} {v : Powers r}
    (h : basis a) (u : basis b) (e : leading l k p 1) (d : leading t j v 1)
    (common : ∀ i, rawHit l a i ↔ rawHit t b i) : k=j :=
  Nat.le_antisymm (raw_lower h e ((common j).mpr (raw_exact u d)))
    (raw_lower u d ((common k).mp (raw_exact h e)))

def rounds (M : Nat) (D : Int) (j : Nat) :=
  M ≤ j ∧ ((j:Int)-D)%3=0 ∧ j<M+3

theorem round_minimum {M : Nat} {D : Int} (h : basis a) (e : leading l k p 1)
    (spacing : ∀ j, rawHit l a j ↔ M ≤ j ∧ ((j:Int)-D)%3=0) :
    rounds M D k := by
  obtain ⟨b,c⟩ := (spacing k).mp (raw_exact h e)
  refine ⟨b,c,?_⟩
  apply Nat.lt_of_not_ge
  intro z
  have v := raw_lower h e ((spacing (k-3)).mpr (by omega))
  omega

end Xinghan.Marked.Residue
