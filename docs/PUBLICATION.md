# Publishing the manuscript and its verification code

Surd AI is the public manuscript byline. The manuscript credits GPT-6.2 Astra for its role in developing and checking the mathematics and code, searching the literature, and preparing the text.

## Prepare the files

From the repository root, run the verifier and build the archives. On Windows, `py -3` can be used in place of `python`.

```sh
python scripts/verify.py
python scripts/package.py
```

Read the verifier's result, then open [the manuscript PDF](../paper/main.pdf) next to [the TeX source](../paper/main.tex). Check the mathematical claims, references, byline and Contributions paragraph. The package script prints the paths it creates in the neighboring `release/` directory. Retain the arXiv source tarball for the submission step. The submitter should review the rights for the article and decide separately what reuse terms to grant for the repository's code. The arXiv choice for a posted version is irrevocable. [arXiv license options](https://info.arxiv.org/help/license/index.html) · [GitHub licensing guidance](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/licensing-a-repository)

## Publish the repository on GitHub

1. Sign in to the intended GitHub account, choose **New repository**, select its owner and the desired visibility, and enter `matrix-multiplication-boundary-rank` as the name. When importing this local history, create an empty remote repository. Copy the remote URL shown by GitHub. [Create a repository](https://docs.github.com/en/repositories/creating-and-managing-repositories/creating-a-new-repository)
2. In a copy containing Git history, inspect `git status`, `git log -1` and `git remote -v`. The prepared local branch is `codex/research-release`. If starting from the repository ZIP, extract it, open the directory containing `paper/` and initialize its history using the commands below. Before committing, include the license file if the author has chosen a code license.

   ```sh
   git init -b main
   git add .
   git diff --cached --stat
   git commit -m "Add the manuscript and reproducible shell-rank constructions"
   ```

3. If the checkout has no `origin`, run `git remote add origin URL-COPIED-FROM-GITHUB`, replacing the final argument with the copied URL. Check that the displayed owner and repository are correct using `git remote get-url origin`. Push the reviewed commit using `git push -u origin HEAD:main`. This command works with either local branch name.
4. Open the remote repository and inspect the PDF, source, verification instructions and author attribution. Under **Releases**, choose **Draft a new release**, assign a version tag to the reviewed commit and attach the artifacts intended for readers. After checking those files, publish the release and copy its permanent tag URL. [Manage GitHub releases](https://docs.github.com/en/repositories/releasing-projects-on-github/managing-releases-in-a-repository)

## Submit the preprint to arXiv

1. Sign in with the corresponding author's arXiv account and start a new submission. Select the Computer Science archive and consider **cs.CC — Computational Complexity** as the primary category. If the account is asked for endorsement, follow the endorsement instructions displayed for this submission. [Submit to arXiv](https://arxiv.org/submit) · [Categories](https://arxiv.org/category_taxonomy) · [Endorsement](https://info.arxiv.org/help/endorsement.html)
2. Review the submittal agreement and license options. The submitter assumes responsibility for the contents and must have authority to grant the chosen rights. arXiv asks authors to disclose significant use of generative AI in the work and reserves the author field for human authors. Keep the Contributions disclosure in the uploaded manuscript. [Submittal agreement](https://info.arxiv.org/help/policies/submission_agreement.html) · [AI policy](https://info.arxiv.org/help/moderation/index.html#policy-for-authors-use-of-generative-ai-language-tools) · [License options](https://info.arxiv.org/help/license/index.html)
3. Upload the arXiv **source tarball** printed by the packager. Select `main.tex` as the main file if prompted. Process the sources, inspect the compilation log and view arXiv's generated PDF. Compare the title page, formulas, theorem numbering and bibliography with the repository PDF. [arXiv TeX submission guide](https://info.arxiv.org/help/submit_tex.html)
4. Enter the title, author and abstract from [the metadata sheet](METADATA.md). The submitter should inspect the generated abstract page and processed manuscript, then make the final submission decision. Track the status from the account. When arXiv announces the paper, add its permanent abstract-page link to the repository and replace the provisional manuscript citation with the announced citation. [Submission overview](https://info.arxiv.org/help/submit/index.html) · [arXiv metadata instructions](https://info.arxiv.org/help/prep.html)

## If submitting to a journal

The author can use the same proof and code release when selecting a journal in algebraic complexity. For one concrete route, the **SIAM Journal on Computing** provides an editorial scope statement, author instructions and an electronic submission portal. Its editors decide whether a submission meets their significance criteria. [Editorial scope](https://epubs.siam.org/journal/sicomp/editorial-policy) · [Author instructions](https://epubs.siam.org/journal/sicomp/instructions-for-authors)

For that journal, check the current requirements on manuscript format, submissions elsewhere, and AI use. SIAM requires human authors to be able to defend the work, to disclose AI use in Acknowledgments or Declarations, and to confirm responsibility for all content. The submitter must personally determine whether those conditions are satisfied before making the declaration. Prepare the journal version accordingly, sign in to the SIAM portal, select **Journal on Computing**, enter the metadata, upload the manuscript and any requested supplementary material, and inspect the generated submission PDF. Record the manuscript number after submission. [SIAM AI policy](https://epubs.siam.org/artificial-intelligence) · [SIAM submission portal](https://peerreview.siam.org/)
