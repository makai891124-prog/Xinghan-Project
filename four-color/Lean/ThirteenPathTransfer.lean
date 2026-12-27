import ThirteenPathDirection

/-! 两条可以任意交叠的路径。第二条路即使经过不在三角形上的边，
    也能改走一条路，每一步或在第一种允许域内，或有相邻三角形。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph)
open Xinghan.Kempe (Walk)

variable {V : Type} {G : Graph V} {a b d w : V} {U T : V → Prop}

def SupportedStep (G : Graph V) (U : V → Prop) (a b : V) :=
  G.edge a b ∧ ((U a ∧ U b) ∨ ∃ u, G.edge b u ∧ G.edge u a)

theorem SupportedStep.rev (e : SupportedStep G U a b) : SupportedStep G U b a := by
  refine ⟨G.symm e.1,?_⟩
  rcases e.2 with h|⟨u,p,q⟩
  · exact .inl h.symm
  exact .inr ⟨u,G.symm q,G.symm p⟩

theorem SupportedStep.direct (e : Kempe.Adj (SupportedStep G U) a b) : SupportedStep G U a b :=
  e.elim id SupportedStep.rev

theorem TriangleSpan.transfer (fill : TriangleSpan G.edge)
    (p : Walk G.edge U d w) (q : Walk G.edge T d w)
    (s : V → Prop) (step : ∀ a b, T a → T b → SupportedStep G U a b → (s a ↔ s b)) :
    s d ↔ s w := by
  let v (a : V) := unitOf (s a)
  let f (a b : V) : Int := if T a ∧ T b then v b - v a else 0
  have zero (a b : V) (e : SupportedStep G U a b) : f a b = 0 := by
    unfold f
    split
    next h => simp [v,step a b h.1 h.2 e]
    rfl
  have symm (a b : V) : f a b = -f b a := by
    simp only [f,show (T b ∧ T a) ↔ T a ∧ T b from and_comm]
    split <;> omega
  have flat (a b u : V) (ab : G.edge a b) (bu : G.edge b u) (ua : G.edge u a) :
      f a b + f b u + f u a = 0 := by
    rw [zero a b ⟨ab,.inr ⟨u,bu,ua⟩⟩,zero b u ⟨bu,.inr ⟨a,ua,ab⟩⟩,
      zero u a ⟨ua,.inr ⟨b,ab,bu⟩⟩]
    rfl
  obtain ⟨ψ,r⟩ := TriangleSpan.exact (H := G) fill symm flat
  have first {x} (k : Walk G.edge U d x) : ψ x = ψ d := by
    induction k with
    | start => rfl
    | @step a b h e m ih =>
      have g := Reduction.undirect (G := G) e
      have eq := (r a b g).symm.trans (zero _ _ ⟨g,.inl ⟨h.ends,m⟩⟩)
      omega
  have second {x} (k : Walk G.edge T d x) : ψ x - ψ d = v x - v d := by
    induction k with
    | start => omega
    | @step a b h e m ih =>
      have eq := r a b (Reduction.undirect e)
      rw [show f a b = v b - v a by simp [f,h.ends,m]] at eq
      omega
  have eq : v d = v w := by have := first p; have := second q; omega
  simp only [v,unitOf] at eq
  grind only

theorem TriangleSpan.supported (fill : TriangleSpan G.edge)
    (p : Walk G.edge U d w) (q : Walk G.edge T d w) :
    Walk (SupportedStep G U) T d w := by
  apply (fill.transfer p q (Walk (SupportedStep G U) T d) ?_).mp
    (.start (Reduction.reverse_walk q).ends)
  exact fun a b h t e => ⟨fun r => r.step (.inl e) t,fun r => r.step (.inr e) h⟩
end Xinghan.Joint
