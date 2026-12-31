// The only JavaScript written by hand. Elm cannot reach localStorage or the
// address bar of a file:// page, and it cannot type into a textarea between
// two keystrokes, so these few lines do.
(function () {
    var key = "elm-prove-skill-tree-v1";
    var saved = null;

    try {
        saved = window.localStorage.getItem(key);
    } catch (error) {
        saved = null;
    }

    var app = Elm.Main.init({
        node: document.getElementById("app"),
        flags: {
            saved: saved,
            hash: window.location.hash,
            width: window.innerWidth
        }
    });

    app.ports.save.subscribe(function (value) {
        try {
            window.localStorage.setItem(key, JSON.stringify(value));
        } catch (error) {
            // Private windows may refuse storage. The course still works.
        }
    });

    // Tab and Enter in an editor. What they type has to be in the textarea
    // before the next key arrives, and Elm only redraws once a frame, so it is
    // typed here. The input event it causes tells Elm the new text.
    var opensBody = /(=|->|\bof|\bthen|\belse|\blet|\()\s*$/;

    document.addEventListener("keydown", function (event) {
        var input = event.target;

        if (!input.classList || !input.classList.contains("editor-input")) {
            return;
        }

        if (event.metaKey || event.ctrlKey || event.altKey || event.shiftKey || event.isComposing) {
            return;
        }

        var typed = null;

        if (event.key === "Tab") {
            typed = "    ";
        } else if (event.key === "Enter") {
            // Keep the indentation of the line being left, and go one level
            // deeper after a line that opens a body.
            var before = input.value.slice(0, input.selectionStart);
            var line = before.slice(before.lastIndexOf("\n") + 1);

            typed = "\n" + /^ */.exec(line)[0] + (opensBody.test(line) ? "    " : "");
        }

        if (typed === null) {
            return;
        }

        event.preventDefault();

        // execCommand keeps the browser's own undo history intact.
        if (!document.execCommand("insertText", false, typed)) {
            input.setRangeText(typed, input.selectionStart, input.selectionEnd, "end");
            input.dispatchEvent(new Event("input", { bubbles: true }));
        }
    });

    window.addEventListener("hashchange", function () {
        app.ports.hashChanged.send(window.location.hash);
    });
})();
