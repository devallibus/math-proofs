import OMAStatements.S_arxiv_1807_06436
import OMAReductions.R_arxiv_1807_06436_R1
import OMAReductions.R_arxiv_1807_06436_R1_H2_R1
import OMAProofs.P_R1_H1
import OMAProofs.P_R1_H2_R1_H1
import OMAProofs.P_R1_H2_R1_H2
import OMAProofs.P_R1_H2_R1_H3
import OMAProofs.P_H4_Mod_H3v2

-- Credit: @devallibus

/-!
# End-to-End Formal Reduction of `arXiv:1807.06436` (Conjecture 1.2) to Single Leaf `H3` (`H3_v2`)

Combines all verified upstream OMA reductions and leaf proofs (`R1`, `R1.H1`, `R1.H2.R1`,
`R1.H2.R1.H1`–`H3`) with our newly proved `H1` (`n = 8` base case), newly proved `H2`
(`σ(G) = 2` non-redundant complement theorem for `n ≥ 9`), and repaired 6-capped degree-excess
reduction `H4_complete_v2`, proving unconditionally in Lean 4.33.1 that the entire 2018
Levene–Oblak–Šmigoc Nordhaus–Gaddum conjecture follows from `H3` (`H3_v2`) alone.
-/

namespace OMA.Arxiv1807_06436_EndToEnd

open SimpleGraph OMA.S_arxiv_1807_06436

theorem conjecture_1_2_of_H3v2
    (h3 : OMA.R_arxiv_1807_06436_R1_H2_R1_H4_R1.H3) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      q G + q Gᶜ ≤ n + 2 ↔
        ¬ (Nonempty (G ≃g pathGraph 4) ∨ Nonempty (G ≃g pathGraph 5) ∨
          Nonempty (G ≃g (pathGraph 5)ᶜ) ∨ Nonempty (G ≃g T22)) :=
  OMA.R_arxiv_1807_06436_R1.main
    OMA.P_R1_H1_solution
    (OMA.R_arxiv_1807_06436_R1_H2_R1.main
      OMA.P_R1_H2_R1_H1_solution
      OMA.P_R1_H2_R1_H2_solution
      OMA.P_R1_H2_R1_H3_solution
      (OMA.H4ModuloH3v2.H4_of_H3v2 h3))

end OMA.Arxiv1807_06436_EndToEnd
