import FifteenJetDecode
import FifteenEchoVolume

/-!
精确自适应下界。树的每一层可以有八个回答，只须对选定的困难子族证明其中至多两个可达。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

variable {X : Type} {k cap t : Nat} {C : X → Prop}
variable {r : X → Marks n → Reply}

inductive Solves (r : X → Marks n → Reply) (cap : Nat) : Nat → (X → Prop) → Prop where
  | endHere {t : Nat} {C : X → Prop} (good : ∀ x y, C x → C y → x=y) : Solves r cap t C
  | ask {t : Nat} {C : X → Prop} (q : Marks n) (cost : q.length≤cap)
      (go : ∀ z, Solves r cap t (fun x => C x ∧ r x q=z)) : Solves r cap (t+1) C

def wins (r : X → Marks n → Reply) (cap t) := Solves r cap t (fun _ => True)

theorem prearranged (qs : List (Marks n)) (h : ∀ q ∈ qs, q.length≤cap)
    (p : ∀ x y, C x → C y → (∀ q ∈ qs, r x q=r y q) → x=y) :
    Solves r cap qs.length C := by
  induction qs generalizing C with
  | nil =>
    exact .endHere fun x y a b => p x y a b (by simp)
  | cons a l ih =>
    apply Solves.ask a (h _ (by simp))
    intro z
    refine ih (fun _ u => h _ (List.mem_cons_of_mem a u)) ?_
    intro x y hx hy ok
    apply p x y hx.1 hy.1
    rintro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact hx.2.trans hy.2.symm
    exact ok _ e

theorem two_paths (f : Word k → X) (inj : ∀ u v, f u=f v → u=v)
    (bit : Reply → Bool)
    (bound : ∀ q : Marks n, q.length≤cap → ∀ u v, bit (r (f u) q)=bit (r (f v) q) →
      r (f u) q=r (f v) q)
    (tree : Solves r cap t C)
    (u : Echo.Spent k) (lim : ∀ i, u i≤1) (valid : ∀ i, 0<u i → C (f i)) :
    Echo.amount k u≤2^t := by
  induction tree generalizing u with
  | endHere good =>
    apply Nat.le_trans _ (Nat.one_le_pow _ _ (by decide))
    exact Echo.one_sum lim fun x y a b => inj x y (good _ _ (valid _ a) (valid _ b))
  | @ask h C q cost _ ih =>
    let g (b : Bool) (i : Word k) := if bit (r (f i) q)=b then u i else 0
    have small (b : Bool) : Echo.amount k (g b)≤2^h := by
      by_cases a : ∃ i, 0<g b i
      · obtain ⟨i,hi⟩ := a
        have gi : bit (r (f i) q)=b := by
          apply Classical.byContradiction; intro z
          simp [g,z] at hi
        refine ih (r (f i) q) (g b) ?_ ?_
        · intro j;unfold g;split
          · exact lim j
          omega
        intro j pos
        unfold g at pos
        split at pos
        · rename_i e
          exact ⟨valid j pos,bound q cost j i (e.trans gi.symm)⟩
        omega
      have off (i) : g b i=0 := Nat.eq_zero_of_not_pos fun z => a ⟨i,z⟩
      rw [Echo.empty_sum off];exact Nat.zero_le _
    have e : u=(fun i => g false i+g true i) := by
      funext i
      simp only [g];cases bit (r (f i) q) <;> simp
    have h₀ := small false
    have h₁ := small true
    rw [e,Echo.sum_add,Nat.pow_succ]
    omega

theorem necessary (f : Word k → X) (inj : ∀ u v, f u=f v → u=v)
    (bit : Reply → Bool)
    (bound : ∀ q : Marks n, q.length≤cap → ∀ u v, bit (r (f u) q)=bit (r (f v) q) →
      r (f u) q=r (f v) q)
    (tree : wins r cap t) : k≤t := by
  have h := two_paths f inj bit bound tree (fun _ => 1) (fun _ => by decide) (fun _ _ => trivial)
  rw [Echo.uniform,Nat.mul_one] at h
  exact Nat.le_of_not_gt fun p => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) p) h

end Xinghan.Marked.Contact.Span.Reach.Tangent
