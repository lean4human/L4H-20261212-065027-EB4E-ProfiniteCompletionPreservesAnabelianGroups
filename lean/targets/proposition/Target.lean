import Mathlib

universe u

def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    [ContinuousInv G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    let hasFactor (S : Type) [Group S] (acceptKernel : Subgroup G → Prop) : Prop :=
      Nontrivial S ∧
        (∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤) ∧
        ∃ (Q : Type) (groupQ : Group Q) (_ : Finite Q),
          letI : Group Q := groupQ
          ∃ f : G →* Q,
            Function.Surjective f ∧ acceptKernel f.ker ∧
            ∃ (n : ℕ) (H : ℕ → Subgroup Q),
              H 0 = ⊤ ∧
              (∀ i : ℕ, i < n →
                H (i + 1) ≤ H i ∧ ((H (i + 1)).subgroupOf (H i)).Normal) ∧
              ∃ q : (H n) →* S, Function.Surjective q
    let allFactorsNonabelian (acceptKernel : Subgroup G → Prop) : Prop :=
      ∀ (S : Type) [Group S] [Finite S],
        hasFactor S acceptKernel → ¬ (∀ a b : S, a * b = b * a)
    allFactorsNonabelian (fun N => IsOpen (N : Set G)) →
      allFactorsNonabelian (fun _ => True)
