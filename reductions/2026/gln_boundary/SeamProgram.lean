import SeamInside
import SeamSharp

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
  A wire has two ends. Each layer replaces its first two ports with
  three, by one split and four adjacent rungs (nine vertices).
  Controls label internal dots only; the underlying diagram depends
  on the number of layers alone.
-/

inductive StripNet : ℕ → Type
  | wire : StripNet 2
  | layer {n : ℕ} (i j k : D) (old : StripNet (n+2)) : StripNet (n+3)

def StripNet.vertices : {n : ℕ} → StripNet n → ℕ
  | _, .wire => 0
  | _, .layer _ _ _ old => old.vertices + 9

theorem StripNet.count {n : ℕ} (t : StripNet n) : t.vertices = 9*(n-2) := by
  induction t with
  | wire => rfl
  | layer i j k old h => rw [vertices,h]; omega

namespace Palette
variable {K : Type} [Field K] (p : Palette K) {n : ℕ}

open Classical

def balanced (x : Word n) : K := if p.charge x = 0 then 1 else 0

def network : {n : ℕ} → StripNet n → Table K n
  | _, .wire => fun x => if x 0 = x 1 then 1 else 0
  | _, .layer i j k old => fun x =>
    p.widen i j k (fun u v => network old (push u (push v (drop (drop (drop x))))))
      (x 0) (drop x 0) (drop (drop x) 0)

lemma network_wire (x : Word 2) : p.network .wire x = p.balanced x := by
  simp only [network,balanced,charge,Fin.sum_univ_two,p.add_zero_iff,p.injective.eq_iff]

lemma network_layer (i j k : D) (old : StripNet (n+2)) (a b c : D) (x : Word n) :
    p.network (.layer i j k old) (push a (push b (push c x))) =
      p.widen i j k (fun u v => p.network old (push u (push v x))) a b c := by
  rw [network]
  simp only [drop_push,push_zero]

/-- No search for a legal word. The controls are written directly from the exponents. -/
def controls : {n : ℕ} → Word n → StripNet (n+2)
  | 0, _ => .wire
  | _+1, d => .layer 0 0 (d 0) (controls (drop d))

lemma flat_step (i j k : D) (old : StripNet (n+2)) (d : Word n)
    (he : ∀ u v x, p.network old (push u (push v x)) =
      p.balanced (push u (push v x)) * p.mark d x)
    (a b c : D) (x : Word n) :
    p.network (.layer i j k old) (push a (push b (push c x))) =
      p.balanced (push a (push b (push c x))) *
        p.mark (push i (push j (push k d))) (push a (push b (push c x))) := by
  let g := fun s : K => (if s + p.charge x = 0 then 1 else 0) * p.mark d x
  have hg : (fun u v => p.network old (push u (push v x))) = p.byCharge g := by
    funext u v
    simp only [he,balanced,charge_push,g,byCharge,add_assoc]
  rw [p.network_layer,hg,p.universal_gate]
  simp only [balanced,g,total,mark_push,charge_push,add_assoc]
  ring

lemma controls_on (d : Word n) (a b : D) (x : Word n) :
    p.network (controls d) (push a (push b x)) =
      p.balanced (push a (push b x)) * p.mark d x := by
  induction n generalizing a b with
  | zero => rw [controls,p.network_wire]; simp [mark]
  | succ m ih =>
    have h := p.flat_step 0 0 (d 0) (controls (drop d)) (drop d) (ih (drop d))
      a b (x 0) (drop x)
    rw [recover x,recover d] at h
    simp only [mark_push,Fin.val_zero,pow_zero,one_mul] at h
    rw [controls]
    exact h

def program (d : Word (n+3)) : StripNet (n+3) :=
  .layer (d 0) (drop d 0) (drop (drop d) 0) (controls (drop (drop (drop d))))

theorem program_on (d x : Word (n+3)) :
    p.network (program d) x = p.balanced x * p.mark d x := by
  have h := p.flat_step (d 0) (drop d 0) (drop (drop d) 0)
    _ (drop (drop (drop d))) (p.controls_on _)
    (x 0) (drop x 0) (drop (drop x) 0) (drop (drop (drop x)))
  simp only [recover] at h
  exact h

def flat (n : ℕ) : StripNet (n+3) := program (fun _ => 0)
def twisted (n : ℕ) : StripNet (n+3) := program (fun _ => 1)

theorem flat_on (n : ℕ) : p.network (flat n) = p.balanced := by
  funext x
  simp [flat,p.program_on,mark]

theorem twisted_on (n : ℕ) : p.network (twisted n) = p.fullTwist := by
  funext x
  rw [twisted,p.program_on]
  by_cases h : p.charge x = 0 <;> simp [balanced,fullTwist,mark,twist,h]

/-- Only new seam dots count here. All internal controls have already been fixed. -/
theorem paired_profiles (n : ℕ) :
    (fun x => p.network (flat n) x * p.network (twisted n) x) = p.fullTwist := by
  funext x
  rw [p.flat_on,p.twisted_on]
  by_cases h : p.charge x = 0 <;> simp [fullTwist,balanced,h]

theorem sharp_network (n : ℕ) :
    let f := fun x => p.network (flat n) x * p.network (twisted n) x
    (∀ d, cost d < 2*(n+3)-3 → p.moment f d = 0) ∧
      p.moment f (summit (n+1)) ≠ 0 := by
  dsimp only
  rw [p.paired_profiles]
  exact ⟨fun d h => p.fullTwist_low d h,p.fullTwist_top n⟩

end Palette
end Xinghan.Boundary
